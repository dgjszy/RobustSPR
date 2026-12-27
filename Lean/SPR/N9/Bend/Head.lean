import Mathlib.Tactic

/-!
# The price of the forward sample at three quarters of the gap
-/

namespace SPR.N9.Bend

noncomputable section


namespace Cost
variable {x n g s d : ℝ}

/-- The sixth degree numerator has a short proof by division by (5x−2)². -/
theorem price (hx : 0 < x) (hu : x < 1) :
    8 * (1 - x) ^ 2 * (10 * x - 3) < x ^ 2 * (1 + x) * (2 + x) ^ 3 := by
  have hr : 0 < 7392 * x / 3125 - 456 / 625 + 4 * (5 * x - 2) ^ 2 := by
    linarith only [hu,sq_nonneg (x - 97 / 250)]
  have ht : 0 < x ^ 4 / 25 + 39 * x ^ 3 / 125 + 602 * x ^ 2 / 625 -
      5248 * x / 3125 + 3864 / 625 - 4 := by
    linarith only [hu,pow_pos hx 4,pow_pos hx 3,pow_pos hx 2]
  linarith only [hr,mul_nonneg ht.le (sq_nonneg (5 * x - 2))]

theorem limit (hx : 0 < x) (hu : x < 1) (he : x * s = 3 / 4) :
    4 * (1 - x) ^ 2 * (3 / 2 + 1 - s) < x * (1 + x / 2) ^ 3 * (1 + x) := by
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [price hx hu,congrArg (fun y => y * (1 - x) ^ 2) he]

theorem three (hx : 0 < x) (hn : 0 < n) (hn' : n ≤ 1 / 2)
    (k : ℕ) (hk : k ≤ 3) :
    (1 + x / 2) ^ 3 - (1 + n * x) ^ k ≤ (1 + x / 2) ^ 2 * x * (3 / 2 - k * n) := by
  let T := 1 + x / 2
  let U := 1 + n * x
  have h₁ : T - U = x * (1 / 2 - n) := by unfold T U; ring
  have h₂ : T - 1 = x / 2 := by unfold T; ring
  have h₃ : 1 ≤ T := by unfold T; linarith only [hx]
  have h₄ : U ≤ T := by unfold T U; linarith only [mul_le_mul_of_nonneg_right hn' hx.le]
  have hp : 0 ≤ U := by unfold U; positivity
  have aux (a b c : ℝ) (ha : a ≤ T) (hb : b ≤ T) (hc : c ≤ T)
      (_ha : 0 ≤ a) (hb' : 0 ≤ b) :
      T ^ 3 - a * b * c ≤ T ^ 2 * ((T - a) + (T - b) + (T - c)) := by
    have he := mul_le_mul ha hb hb' (one_pos.trans_le h₃).le
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) (one_pos.trans_le h₃).le,
      mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hc)]
  change T ^ 3 - U ^ k ≤ T ^ 2 * x * (3 / 2 - k * n)
  interval_cases k
  · have h := aux 1 1 1 h₃ h₃ h₃ zero_le_one zero_le_one
    rw [h₂] at h
    norm_num
    linarith only [h]
  · have h := aux U 1 1 h₄ h₃ h₃ hp zero_le_one
    rw [h₁,h₂] at h
    norm_num
    linarith only [h]
  · have h := aux U U 1 h₄ h₄ h₃ hp hp
    rw [h₁,h₂] at h
    norm_num
    linarith only [h]
  · have h := aux U U U h₄ h₄ h₄ hp hp
    rw [h₁] at h
    norm_num
    linarith only [h]

end Cost

end
end SPR.N9.Bend

