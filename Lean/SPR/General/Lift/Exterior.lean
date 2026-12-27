import SPR.General.RawSupports

/-!
# Uniform translation into a stable outer box

First reserve a little room at every upper endpoint. A common positive
rescaling supplies slack on both sides. Negative horizontal translation
then sends all the original sources inside the new stable family.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

variable {n : ℕ} (K : RawBox n)

theorem outer (hs : K.Stable) :
    ∃ J : RawBox n, J.Stable ∧ ∀ i, J.lower i < K.lower i ∧ K.upper i < J.upper i := by
  obtain ⟨r, hr, hroom⟩ := K.upper_room hs
  let L : RawBox n := {
    lower := K.lower
    upper := fun i ↦ K.upper i + r
    positive := K.positive
    ordered := fun i ↦ (K.ordered i).trans (le_add_of_nonneg_right hr.le) }
  have hl := L.stable_iff_chart.mpr (fun x hx ↦ hroom x hx.1 hx.2)
  have ho : IsOpen {u : ℝ | ∀ i, u * K.upper i < L.upper i} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite (fun _ ↦ isOpen_lt
      (continuous_id.mul continuous_const) continuous_const)
  have h1 : (1 : ℝ) ∈ {u : ℝ | ∀ i, u * K.upper i < L.upper i} := by
    intro i
    simpa [L] using hr
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp ho 1 h1
  let u := 1 + e/2
  have hu : 1 < u := by unfold u; linarith
  have hp : 0 < u := zero_lt_one.trans hu
  have hub : ∀ i, u * K.upper i < L.upper i := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, show u - 1 = e/2 by unfold u; ring, abs_of_pos (half_pos he)]
    exact half_lt_self he
  let J : RawBox n := {
    lower := fun i ↦ L.lower i / u
    upper := fun i ↦ L.upper i / u
    positive := fun i ↦ div_pos (L.positive i) hp
    ordered := fun i ↦ div_le_div_of_nonneg_right (L.ordered i) hp.le }
  refine ⟨J, J.stable_iff_projective.mpr ?_, fun i ↦ ?_⟩
  · intro p ph
    obtain ⟨hm, hd, c, hc, ha⟩ := (J.projective_iff p).mp ph
    apply L.stable_iff_projective.mp hl
    have hc' := mul_pos hc hp
    refine (L.projective_iff p).mpr ⟨hm, hd, c*u, hc', (natDegree_C_mul hc'.ne').trans hd, ?_⟩
    intro i
    have hi := ha.2 i
    simp only [J, coeff_C_mul] at hi
    rw [coeff_C_mul, mul_right_comm]
    exact ⟨(div_le_iff₀ hp).mp hi.1, (le_div_iff₀ hp).mp hi.2⟩
  · exact ⟨div_lt_self (K.positive i) hu,
      (lt_div_iff₀ hp).mpr ((mul_comm _ _).trans_lt (hub i))⟩

private theorem continuous_coeff_shift (i : Fin (n + 1)) :
    Continuous (fun x : ℝ × RowSpace n ↦ (taylor x.1 (polynomial x.2)).coeff i) := by
  simp only [polynomial, map_sum, finsetSum_coeff, taylor_mul, taylor_C, coeff_C_mul]
  simp only [taylor_coeff]
  fun_prop

/-- A whole family can be translated by the same small negative number.
The leading interval is treated just like every other interval. -/
theorem shifted_outer (hs : K.Stable) :
    ∃ J : RawBox n, J.Stable ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ a, K.Contains a → J.Contains (taylor (-δ) a) := by
  obtain ⟨J, hJ, hout⟩ := K.outer hs
  let good (x : ℝ × RowSpace n) := ∀ i : Fin (n + 1),
    J.lower i < (taylor x.1 (polynomial x.2)).coeff i ∧
    (taylor x.1 (polynomial x.2)).coeff i < J.upper i
  have hopen : IsOpen {x | good x} := by
    simp only [good, setOf_forall]
    exact isOpen_iInter_of_finite (fun i ↦ (isOpen_lt continuous_const
      (continuous_coeff_shift i)).inter (isOpen_lt (continuous_coeff_shift i) continuous_const))
  have ho := isOpen_universal_compact (p := good)
    (isCompact_Icc (a := K.lower) (b := K.upper)) hopen
  have h0 : ∀ v ∈ Icc K.lower K.upper, good (0, v) := by
    intro v hv i
    simpa only [taylor_zero, polynomial_coeff] using
      And.intro ((hout i).1.trans_le (hv.1 i)) ((hv.2 i).trans_lt (hout i).2)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  refine ⟨J, hJ, r/2, half_pos hr, fun a ha ↦ ⟨by simpa using ha.1, fun i ↦ ?_⟩⟩
  have hδ : -(r/2) ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have h := hball hδ (fun j ↦ a.coeff j) ⟨fun j ↦ (ha.2 j).1, fun j ↦ (ha.2 j).2⟩ i
  change J.lower i < (taylor (-(r/2)) (numeratorPoly (n := n) (fun j ↦ a.coeff j))).coeff i ∧
    (taylor (-(r/2)) (numeratorPoly (n := n) (fun j ↦ a.coeff j))).coeff i < J.upper i at h
  rw [numeratorPoly_eq_of_degree ha.1.le] at h
  exact ⟨h.1.le, h.2.le⟩

end SPR.General.WideBoxes.RawBox
