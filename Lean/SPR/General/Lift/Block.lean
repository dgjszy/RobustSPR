import SPR.General.Lift.Extension

/-!
# A compact obstruction at arbitrary degree

Use all nonzero polynomials with nonnegative coefficients up to a
specified degree. If each has a strict negative test, the same is
true after adjoining a sufficiently small fixed leading coefficient.
The degree bound for the test polynomial is independent of the order.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

variable {n m : ℕ} {K : RawBox n}

/-- A strict negative test for each polynomial in the coefficient cone.
No sign constraint is imposed on an original SPR solution. -/
def Blocks (K : RawBox n) (m : ℕ) : Prop :=
  ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ m → (∀ j, 0 ≤ b.coeff j) →
    ∃ a, K.Contains a ∧ ∃ w : ℝ, Segment.pairing a b w < 0

theorem Blocks.failed (hk : K.Blocks m) (hle : n ≤ m) (hs : K.Stable) : ¬ K.Solved := by
  rintro ⟨b, hb, hr⟩
  have ha := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  obtain ⟨p, hp, _⟩ := K.projective_of_contains ha
  have hne : b ≠ 0 := by
    intro he
    have hc := zero_pos ha (hr _ ha 0)
    simp [he] at hc
  have hnn := Pole.coeff_nonneg hp.1 hp.2.1 (K.stable_iff_projective.mp hs p hp)
    hb hne ((K.ratio_iff_projective b).mp hr _ hp)
  obtain ⟨a, hmem, w, hw⟩ := hk b hne (hb.trans_le hle) hnn
  exact hw.not_ge ((Segment.frequencySPR_iff_pairing_pos (hs _ hmem)).mp (hr _ hmem) w).le

private def bad (K : RawBox n) (y : ℝ × RowSpace m) : Prop :=
  ∃ a, K.Contains a ∧ ∃ w : ℝ, Segment.pairing
    (a + C y.1 * X^(n + 1)) (numeratorPoly y.2) w < 0

private theorem open_bad (K : RawBox n) : IsOpen {y : ℝ × RowSpace m | K.bad y} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨a, ha, w, hw⟩
  let f (x : ℝ × RowSpace m) :=
    Segment.pairing (a + C x.1 * X^(n + 1)) (numeratorPoly x.2) w
  have hc : Continuous f := by
    have hnum := (Pole.evaluation_continuous (n := m) (axis w)).comp
      (continuous_snd (X := ℝ))
    have hden : Continuous (fun x : ℝ × RowSpace m ↦
        Segment.value (a + C x.1 * X^(n + 1)) (axis w)) := by
      simp only [Segment.value, eval₂_add, eval₂_mul, eval₂_C, Complex.coe_algebraMap]
      fun_prop
    exact Complex.continuous_re.comp (hnum.mul hden.star)
  apply Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds
    (show f y < 0 from hw))
  exact fun _ ht ↦ ⟨a, ha, w, ht⟩

/-- A common neighborhood works for every vector in a compact simplex.
The new coefficient is fixed and all old endpoints are unchanged. -/
theorem Blocks.extend (h : K.Blocks m) (hs : K.Stable) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, ∀ hd : 0 < δ, δ < r →
      (K.extend δ hd).Stable ∧ (K.extend δ hd).Blocks m := by
  have ho := isOpen_universal_compact (p := K.bad)
    (isCompact_stdSimplex ℝ (Fin (m + 1))) (K.open_bad (m := m))
  have hmem : ∀ x ∈ stdSimplex ℝ (Fin (m + 1)), K.bad (0, x) := by
    intro x hx
    simpa only [bad, map_zero, zero_mul, add_zero] using
      h _ (Pole.polynomial_ne hx) (natDegree_numeratorPoly_le x) (Pole.polynomial_nonneg hx)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 hmem
  obtain ⟨u, hu, hext⟩ := K.stable_extend hs
  refine ⟨min u r, lt_min hu hr, fun δ hd hδ ↦
    ⟨hext δ hd (hδ.trans_le (min_le_left ..)), ?_⟩⟩
  intro b hne hb hnn
  obtain ⟨x, hx, c, hc, he⟩ := Pole.compact_vectors hne hb hnn
  have hδ' : δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
    exact hδ.trans_le (min_le_right ..)
  obtain ⟨a, ha, w, hw⟩ := hball hδ' _ hx
  refine ⟨_, (K.contains_extend hd _).mpr ⟨a, ha, rfl⟩, w, ?_⟩
  have hmul (q : ℝ[X]) : Segment.pairing q (C c * b) w = c * Segment.pairing q b w := by
    simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
    ring
  change Segment.pairing (a + C δ * X^(n + 1)) (numeratorPoly x) w < 0 at hw
  rw [he, hmul] at hw
  exact neg_of_mul_neg_right hw hc.le

end SPR.General.WideBoxes.RawBox
