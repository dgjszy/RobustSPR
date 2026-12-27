import SPR.General.Prescribed.Dilation
import SPR.General.Prescribed.Positive

/-!
# A compact collection of bounded degree cannot escape to infinity

Given an obstruction to the one-degree upper direction, compress the
original box by one common frequency scale. This excludes a prescribed
compact collection of stable factors, even if their degrees are large.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes Set

noncomputable section

variable {n q m : ℕ} {K : RawBox n} {D : Set (RowSpace q)}

/-- Coefficient vectors for stable polynomials with positive leading
coefficient. Different degrees up to the ambient bound are allowed. -/
def Valid (D : Set (RowSpace q)) : Prop :=
  ∀ u ∈ D, IsHurwitz (numeratorPoly u) ∧ 0 < (numeratorPoly u).leadingCoeff

private def bad (K : RawBox n) (y : ℝ × RowSpace q × RowSpace m) : Prop :=
  ∃ a, K.Contains a ∧ ∃ z : ℂ, 0 ≤ z.re ∧
    dot (Segment.value (numeratorPoly y.2.2) z)
      (Segment.value (numeratorPoly y.2.1) (y.1 * z) * Segment.value a z) < 0

private theorem open_bad (K : RawBox n) : IsOpen
    {y : ℝ × RowSpace q × RowSpace m | bad K y} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨a, ha, z, hz, he⟩
  let F (x : ℝ × RowSpace q × RowSpace m) :=
    dot (Segment.value (numeratorPoly x.2.2) z)
      (Segment.value (numeratorPoly x.2.1) (x.1 * z) * Segment.value a z)
  have hc : Continuous F := by
    have h₁ := (Pole.evaluation_continuous (n := m) z).comp
      (show Continuous (fun x : ℝ × RowSpace q × RowSpace m ↦ x.2.2) by fun_prop)
    have h₂ : Continuous (fun x : ℝ × RowSpace q × RowSpace m ↦
        Segment.value (numeratorPoly x.2.1) (x.1 * z)) := by
      simp only [Segment.value, numeratorPoly, polynomial, eval₂_finsetSum, eval₂_mul,
        eval₂_C, eval₂_pow, eval₂_X, Complex.coe_algebraMap]
      fun_prop
    exact Complex.continuous_re.comp
      (h₁.mul ((h₂.mul continuous_const).star))
  apply Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds
    (show F y < 0 from he))
  exact fun _ ht ↦ ⟨a, ha, z, hz, ht⟩

private theorem at_limit (hb : K.Blocks (n + 1)) (hv : Valid D) {u : RowSpace q}
    (hu : u ∈ D) {v : RowSpace m} (hw : v ∈ stdSimplex ℝ (Fin (m + 1))) :
    bad K (0, u, v) := by
  let f := numeratorPoly v
  have hne : f ≠ 0 := Pole.polynomial_ne hw
  have hnn : ∀ j, 0 ≤ f.coeff j := Pole.polynomial_nonneg hw
  have ht : 0 < f.leadingCoeff := (hnn _).lt_of_ne (leadingCoeff_ne_zero.mpr hne).symm
  obtain ⟨hg, hp⟩ := hv _ hu
  have h0 := Hurwitz.hurwitz_coeff_pos hg hp 0 (Nat.zero_le _)
  by_contra h
  have hh (a) (ha : K.Contains a) : Pass a f := by
    intro z hz
    apply nonneg_of_mul_nonneg_right _ h0
    rw [← dot_scale]
    have he : Segment.value (numeratorPoly u) ((0 : ℝ) * z) =
        ((numeratorPoly u).coeff 0 : ℂ) := by simp [Segment.value]
    rw [← he]
    exact le_of_not_gt (fun hlt ↦ h ⟨a, ha, z, hz, hlt⟩)
  have hm := K.corner_contains 0
  have hd := degree_bound (lead hm) ht (hh _ hm)
  rw [hm.1] at hd
  obtain ⟨a, ha, w, hl⟩ := hb _ hne hd hnn
  exact hl.not_ge ((hh _ ha).boundary w)

/-- Any one compact family of stable factors of bounded degree can be
excluded simultaneously, using every sufficiently small positive scale. -/
theorem escape (hs : K.Stable) (hb : K.Blocks (n + 1)) (hc : IsCompact D) (hv : Valid D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, ∀ hd : 0 < d, d < ε →
      ∀ u ∈ D, ¬ FixedFactor.Solved (stretch K hd) (numeratorPoly u) := by
  let m := n + q
  have ho := isOpen_universal_compact (p := bad K)
    (hc.prod (isCompact_stdSimplex ℝ (Fin (m + 1)))) (open_bad K)
  have hzero : ∀ x ∈ D ×ˢ stdSimplex ℝ (Fin (m + 1)), bad K (0, x) :=
    fun _ hx ↦ at_limit hb hv hx.1 hx.2
  obtain ⟨ε, he, hball⟩ := Metric.isOpen_iff.mp ho 0 hzero
  refine ⟨ε, he, fun d hd he' u hu H ↦ ?_⟩
  obtain ⟨hg, hl⟩ := hv _ hu
  have hlead : 0 < (dil d (numeratorPoly u)).leadingCoeff := by
    rw [leadingCoeff, dil_degree hd, dil_coeff]
    exact mul_pos hl (pow_pos hd _)
  obtain ⟨f, hn, hf, hp, hpass⟩ :=
    on_box hs (dil_stable hd hg) hlead (transfer hd H)
  have hdeg : f.natDegree ≤ m := by
    rw [hf, dil_degree hd]
    exact Nat.add_le_add_left (natDegree_numeratorPoly_le _) n
  obtain ⟨v, hw, c, hcp, hcv⟩ := Pole.compact_vectors hn hdeg hp
  have hd' : d ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
    exact he'
  obtain ⟨a, ha, z, hz, hneg⟩ := hball hd' (u, v) ⟨hu, hw⟩
  have hval (b p : ℝ[X]) : Segment.value (b * p) z = Segment.value b z * Segment.value p z :=
    eval₂_mul ..
  have hcon := hpass a ha z hz
  rw [hval, dil_value] at hcon
  change dot (Segment.value (numeratorPoly v) z)
    (Segment.value (numeratorPoly u) (d * z) * Segment.value a z) < 0 at hneg
  rw [hcv, hval, show Segment.value (C c) z = (c : ℂ) by simp [Segment.value],
    dot_scale_left] at hneg
  exact hneg.not_ge (mul_nonneg hcp.le hcon)

end

end SPR.General.Prescribed
