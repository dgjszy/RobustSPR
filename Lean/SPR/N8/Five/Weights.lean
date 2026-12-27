import SPR.N8.Five.Gain

/-!
# Transferring the weighted endpoint inequality to the reciprocal
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

/-- The four inputs are the values and cubic derivative deficits, each
multiplied by the cube of the opposite abscissa. -/
theorem reciprocal {A B U V m p k : ℝ} (hb : 0 < B) (ha : B ≤ A)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hp : 0 < p) (hm : 0 < m)
    (hk : 0 < k) (hl : k ≤ p) (he : m * U ≤ 2 * p * (A - B) + p * V) :
    k * m * (B / A) * U ≤ 2 * p ^ 2 * (A - B) + k * p * (A / B) * V := by
  have hx := div_le_one_of_le₀ ha (hb.trans_le ha).le
  have hy := (one_le_div hb).mpr ha
  linarith only [mul_le_mul_of_nonneg_left he hk.le,
    mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_pos hk hm).le hu),
    mul_le_mul_of_nonneg_left hy (mul_nonneg (mul_pos hk hp).le hv),
    mul_nonneg (mul_pos zero_lt_two hp).le
      (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ha))]

theorem weights {a b u v m p k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hp : 0 < p)
    (he : k * m * (b * m ^ 3 / (a * p ^ 3)) * (u * p ^ 3) ≤
      2 * p ^ 2 * (a * p ^ 3 - b * m ^ 3) + k * p * (a * p ^ 3 / (b * m ^ 3)) * (v * m ^ 3)) :
    k * (m / p) ^ 2 * (m ^ 2 * u / a ^ 2) ≤
      2 * (p ^ 3 / b - m ^ 3 / a) + k * (p ^ 2 * v / b ^ 2) := by
  apply le_of_mul_le_mul_left _ (show 0 < a*b*p^2 by positivity)
  convert he using 1 <;> field_simp

end
end SPR.N8.Five
