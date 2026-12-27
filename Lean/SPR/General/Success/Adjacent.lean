import SPR.General.Success.Axis
import SPR.General.RadiusBound.NominalAxes

/-!
# The two lowest or two highest powers at any order

For every squared frequency t>0 the parity Wronskian is positive.
Its numerator uses only the derivatives of the two parity blocks.
This removes the two lowest coefficients simultaneously. Reversal
gives the other endpoint, where the leading coefficient can vary.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial RadiusBound Loss

noncomputable section

variable {n : ℕ} {K : RawBox n}

/-- A polynomial independent of the two lowest coefficients. -/
def descent (a : ℝ[X]) : ℝ[X] :=
  assemble (euler (oddAxis a)) (-(evenAxis a).derivative)

theorem descent_eq {a b : ℝ[X]} (h : ∀ i : ℕ, 2 ≤ i → a.coeff i = b.coeff i) :
    descent a = descent b := by
  have ho : euler (oddAxis a) = euler (oddAxis b) := by
    ext i
    rw [coeff_euler, coeff_euler, coeff_oddAxis, coeff_oddAxis]
    cases i with
    | zero => simp
    | succ i => rw [h _ (by omega)]
  have he : (evenAxis a).derivative = (evenAxis b).derivative := by
    ext i
    rw [coeff_derivative, coeff_derivative, coeff_evenAxis, coeff_evenAxis, h _ (by omega)]
  rw [descent, descent, ho, he]

theorem descent_degree {a : ℝ[X]} (hn : 2 ≤ n) (hd : a.natDegree = n) :
    (descent a).natDegree ≤ n - 1 := by
  apply degree_assemble (by omega)
  · have h := oddAxis_degree_le hd.le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_euler, coeff_eq_zero_of_natDegree_lt (h.trans_lt hi), zero_mul]
  · rw [natDegree_neg]
    have h := (natDegree_derivative_le (evenAxis a)).trans
      (Nat.sub_le_sub_right (evenAxis_degree_le hd.le) 1)
    omega

theorem wronskians_raw (hs : K.Stable) (hn : 2 ≤ n) {a : ℝ[X]}
    (ha : K.Contains a) {t : ℝ} (ht : 0 < t) :
    0 < (axisWronskian (evenAxis a) (oddAxis a)).eval t ∧
    0 < (axisWronskianOne (evenAxis a) (oddAxis a)).eval t := by
  obtain ⟨p, hp, r, hr, rfl⟩ := K.projective_of_contains ha
  have hw := nominal_wronskians_pos hp.1 hp.2.1 hn
    (K.stable_iff_projective.mp hs p hp) ht
  have he : evenAxis (C r * p) = C r * evenAxis p := by
    ext i
    rw [coeff_evenAxis, coeff_C_mul, coeff_C_mul, coeff_evenAxis]
    ring
  have ho : oddAxis (C r * p) = C r * oddAxis p := by
    ext i
    rw [coeff_oddAxis, coeff_C_mul, coeff_C_mul, coeff_oddAxis]
    ring
  rw [he, ho]
  have eq (f g : ℝ[X]) : axisWronskian (C r * f) (C r * g) =
      C (r^2) * axisWronskian f g := by
    simp only [axisWronskian, euler, derivative_C_mul, map_pow]
    ring
  have eq' (f g : ℝ[X]) : axisWronskianOne (C r * f) (C r * g) =
      C (r^2) * axisWronskianOne f g := by
    rw [axisWronskianOne, eq, axisWronskianOne, map_pow]
    ring
  rw [eq, eq', eval_mul, eval_C, eval_mul, eval_C]
  exact ⟨mul_pos (sq_pos_of_pos hr) hw.1, mul_pos (sq_pos_of_pos hr) hw.2⟩

theorem wronskian_raw (hs : K.Stable) (hn : 2 ≤ n) {a : ℝ[X]}
    (ha : K.Contains a) {t : ℝ} (ht : 0 < t) :
    0 < (axisWronskian (evenAxis a) (oddAxis a)).eval t :=
  (wronskians_raw hs hn ha ht).1

/-- This test is pointwise independent of the choice of constant and linear terms. -/
theorem pairing_descent (hs : K.Stable) (hn : 2 ≤ n) {a : ℝ[X]} (ha : K.Contains a)
    {w : ℝ} (hw : 0 < w ^ 2) : 0 < Segment.pairing a (descent a) w := by
  rw [pairing_axes, descent, even_assemble, odd_assemble, eval_neg]
  have h := wronskian_raw hs hn ha hw
  simp only [axisWronskian, eval_sub, eval_mul, eval_euler] at h
  rw [eval_euler]
  linarith only [h]

/-- Only powers 0 and 1 may move. Their widths can be arbitrary subject to stability. -/
theorem lowest (hn : 2 ≤ n) (hs : K.Stable)
    (hk : ∀ i, 2 ≤ (i : Fin (n + 1)).val → K.lower i = K.upper i) : K.Solved := by
  let a := polynomial K.lower
  have ha : K.Contains a := K.contains_polynomial _ (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  have hd := descent_degree hn ha.1
  have h0 : (descent a).coeff 0 = 0 := by
    rw [descent, show 0 = 2 * (0 : ℕ) from rfl, coeff_assemble_even, coeff_euler]
    simp
  have hz : (descent a).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  apply solved_of_open_axis hs (hd.trans (Nat.sub_le ..)) h0.symm.le hz.symm.le
  intro p hp w hw
  have he : descent a = descent p := by
    apply descent_eq
    intro j hj
    by_cases h : j < n + 1
    · let i : Fin (n + 1) := ⟨j, h⟩
      have hl := hp.2 i
      rw [← hk i hj] at hl
      exact (polynomial_coeff _ i).trans (le_antisymm hl.1 hl.2)
    · rw [coeff_eq_zero_of_natDegree_lt (ha.1.trans_lt (by omega : n < j)),
        coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (by omega : n < j))]
  rw [he]
  exact pairing_descent hs hn hp hw

/-- The leading and next-to-leading coefficients may both vary independently. -/
theorem highest (hn : 2 ≤ n) (hs : K.Stable)
    (hk : ∀ i, (i : Fin (n + 1)).val + 2 ≤ n → K.lower i = K.upper i) : K.Solved := by
  apply (solved_iff_flip hs).mpr
  apply lowest hn (stable_flip hs)
  intro i hi
  exact hk i.rev (by rw [Fin.val_rev]; omega)

end
end SPR.General.WideBoxes.RawBox
