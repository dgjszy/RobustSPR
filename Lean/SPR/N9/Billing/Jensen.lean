import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Two supporting lines with the same equality pair
-/

namespace SPR.N9.Billing

noncomputable section


variable {x y d : ℝ}

theorem tangent (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) :
    2 - x - y ≤ 2 - 3 * d + d ^ 3 / (x * y) ∧
    (3 / d - 2) / (x * y) - 1 / d ^ 3 ≤ (1 / x + 1 / y - 2) / (x * y) := by
  let z := Real.sqrt (x * y)
  have hp := mul_pos hx hy
  have hz : 0 < z := Real.sqrt_pos.mpr hp
  have he : z ^ 2 = x * y := Real.sq_sqrt hp.le
  have hm : 2 * z ≤ x + y := by
    apply le_of_sq_le_sq _ (add_pos hx hy).le
    linarith only [he,sq_nonneg (x - y)]
  constructor
  · have h₁ := mul_nonneg (sq_nonneg (z - d)) (show 0 ≤ 2 * z + d by positivity)
    rw [← he]
    field_simp
    linarith only [h₁,mul_le_mul_of_nonneg_left hm (sq_nonneg z)]
  have h₁ := mul_nonneg (sq_nonneg (z - d)) (show 0 ≤ 2 * d + z by positivity)
  rw [show 1 / x + 1 / y = (x + y) / (x * y) by field_simp; ring,← he]
  field_simp
  linarith only [mul_nonneg hz.le h₁,mul_le_mul_of_nonneg_left hm (pow_pos hd 3).le]

end
end SPR.N9.Billing

