import SPR.General.Lift.Reversal

/-!
# A fixed additional leading coefficient above a free leader

After adding ε X^(n + 1) every old coefficient remains independent, and
the new box is a fixed-leader box of order n + 1. Near infinity, divide by
s^n so that the extra term has nonnegative real part on the right half-plane.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

variable {n : ℕ} (K : RawBox n)

noncomputable section

/-- The single new coefficient is fixed, even when the previous leader varied. -/
def extend (δ : ℝ) (hd : 0 < δ) : RawBox (n + 1) where
  lower := Fin.snoc K.lower δ
  upper := Fin.snoc K.upper δ
  positive := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa using hd
    | cast j => simpa using K.positive j
  ordered := by
    intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simpa using K.ordered j

private theorem snoc_eq (v : RowSpace n) (δ : ℝ) :
    polynomial (Fin.snoc v δ) = polynomial v + C δ * X^(n + 1) := by
  simp [polynomial, Fin.sum_univ_castSucc]

theorem contains_extend {δ : ℝ} (hd : 0 < δ) (p : ℝ[X]) :
    (K.extend δ hd).Contains p ↔
      ∃ a, K.Contains a ∧ p = a + C δ * X^(n + 1) := by
  constructor
  · intro hp
    let v : RowSpace n := fun i ↦ p.coeff i
    have hmem : K.Contains (polynomial v) := by
      apply K.contains_polynomial
      intro i
      simpa [v, extend] using hp.2 i.castSucc
    refine ⟨_, hmem, ?_⟩
    have he : Fin.snoc v δ = (fun i : Fin (n + 1 + 1) ↦ p.coeff i) := by
      funext i
      induction i using Fin.lastCases with
      | last =>
        have h : δ ≤ p.coeff (n + 1) ∧ p.coeff (n + 1) ≤ δ := by
          simpa [extend] using hp.2 (Fin.last (n + 1))
        simpa using h.1.antisymm h.2
      | cast j => simp [v]
    rw [← snoc_eq, he]
    exact (numeratorPoly_eq_of_degree hp.1.le).symm
  · rintro ⟨a, ha, rfl⟩
    let v : RowSpace n := fun i ↦ a.coeff i
    have hv : polynomial v = a := numeratorPoly_eq_of_degree ha.1.le
    rw [← show polynomial (Fin.snoc v δ) = a + C δ * X^(n + 1) by rw [snoc_eq, hv]]
    apply contains_polynomial
    intro i
    induction i using Fin.lastCases with
    | last => simp [extend]
    | cast j => simpa [v, extend] using ha.2 j

private theorem joint_eval :
    Continuous (fun x : RowSpace n × ℂ ↦ Segment.value (polynomial x.1) x.2) := by
  simp only [Segment.value, polynomial, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow,
    eval₂_X, Complex.coe_algebraMap]
  fun_prop

theorem positive_near_zero :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ a, K.Contains a →
      0 < (Segment.value a z).re := by
  have ho : IsOpen {z : ℂ | ∀ x ∈ Icc K.lower K.upper,
      0 < (Segment.value (polynomial x) z).re} :=
    isOpen_universal_compact isCompact_Icc (isOpen_lt continuous_const
      (Complex.continuous_re.comp (joint_eval.comp continuous_swap)))
  have h₀ : (0 : ℂ) ∈ {z : ℂ | ∀ x ∈ Icc K.lower K.upper,
      0 < (Segment.value (polynomial x) z).re} := by
    intro v hv
    have h : 0 < (polynomial v).coeff ((0 : Fin (n + 1)) : ℕ) := by
      rw [polynomial_coeff]
      exact (K.positive _).trans_le (hv.1 _)
    simpa [Segment.value] using h
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp ho 0 h₀
  refine ⟨R, hR, fun z hz a ha ↦ ?_⟩
  have hv := hsub hz (fun i ↦ a.coeff i) ⟨fun i ↦ (ha.2 i).1, fun i ↦ (ha.2 i).2⟩
  have he : polynomial (fun i : Fin (n + 1) ↦ a.coeff i) = a :=
    numeratorPoly_eq_of_degree ha.1.le
  rwa [he] at hv

/-- Small leading extensions are strictly stable simultaneously for the whole raw box. -/
theorem stable_extend (hs : K.Stable) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, ∀ hd : 0 < δ, δ < r → (K.extend δ hd).Stable := by
  obtain ⟨R, hR, hsub⟩ := K.flip.positive_near_zero
  let D := {z : ℂ | 0 ≤ z.re} ∩ Metric.closedBall (0 : ℂ) R⁻¹
  have hc : IsCompact D :=
    (isCompact_closedBall (0 : ℂ) R⁻¹).inter_left
      (isClosed_le continuous_const Complex.continuous_re)
  let F (p : ℝ × (RowSpace n × ℂ)) :=
    Segment.value (polynomial p.2.1) p.2.2 + (p.1 : ℂ) * p.2.2 ^ (n + 1)
  have hf : Continuous F := (joint_eval.comp continuous_snd).add (by fun_prop)
  have ho : IsOpen {δ : ℝ | ∀ p ∈ Icc K.lower K.upper ×ˢ D, F (δ, p) ≠ 0} :=
    isOpen_universal_compact (isCompact_Icc.prod hc)
      (isOpen_ne_fun hf (continuous_const (y := (0 : ℂ))))
  have hm : (0 : ℝ) ∈ {δ : ℝ | ∀ p ∈ Icc K.lower K.upper ×ˢ D, F (δ, p) ≠ 0} := by
    intro p hp
    have ha := K.contains_polynomial p.1 (fun i ↦ ⟨hp.1.1 i, hp.1.2 i⟩)
    simpa [F] using Segment.value_ne_zero (hs _ ha) hp.2.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 hm
  refine ⟨r, hr, fun δ hd hδ p hp ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := (K.contains_extend hd p).mp hp
  intro z hroot
  by_contra! hz
  have hval : Segment.value a z + (δ : ℂ) * z ^ (n + 1) = 0 := by
    simpa [IsRoot, eval_map, Segment.value] using hroot
  by_cases hb : ‖z‖ ≤ R⁻¹
  · have hmem : δ ∈ Metric.ball (0 : ℝ) r := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hd] using hδ
    let v : RowSpace n := fun i ↦ a.coeff i
    have hv : v ∈ Icc K.lower K.upper := ⟨fun i ↦ (ha.2 i).1, fun i ↦ (ha.2 i).2⟩
    have he : polynomial v = a := numeratorPoly_eq_of_degree ha.1.le
    apply hball hmem (v,z) ⟨hv, hz, Metric.mem_closedBall.mpr (by simpa using hb)⟩
    simpa only [F, he] using hval
  · have hg := lt_of_not_ge hb
    have hpos := (inv_pos.mpr hR).trans hg
    have hn := norm_pos_iff.mp hpos
    have hnear : z⁻¹ ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_comm₀ hpos hR).mpr hg
    have hrev := hsub z⁻¹ hnear _ (mem_flip ha)
    have ht : 0 < (Segment.value (reflect n a) z⁻¹ + (δ : ℂ) * z).re := by
      simpa using add_pos_of_pos_of_nonneg hrev (mul_nonneg hd.le hz)
    rw [← value_flip ha.1.le hn, pow_succ, mul_comm (z^n), ← mul_assoc (δ : ℂ),
      ← add_mul] at hval
    have hbad := (mul_eq_zero.mp hval).resolve_right (pow_ne_zero _ hn)
    exact ht.ne' (by rw [hbad]; rfl)

end
end SPR.General.WideBoxes.RawBox
