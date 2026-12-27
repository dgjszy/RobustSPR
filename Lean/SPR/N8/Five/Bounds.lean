import SPR.N8.Five.Roots

/-!
# Unscaled distances from the second odd reading
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

namespace Bounds

variable {a b r d O v τ β : ℝ}

/-- A sum of two squares estimate retaining the gap r. -/
theorem spread (ha : 0 < a) (hb : b < a) (hr : 0 < r)
    (ha' : 0 < b) (h : d * (a + b + r) ≤ a * b) (ho : a + b - d ≤ O) :
    2 * (a + r) * d ≤ a * (O - d) := by
  apply le_of_mul_le_mul_left _ (add_pos (add_pos ha ha') hr)
  have h₁ := mul_le_mul_of_nonneg_left ho (mul_pos (add_pos (add_pos ha ha') hr) ha).le
  have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*a+2*r by positivity)
  have h₃ := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hb.le))
    (add_pos (sub_pos.mpr hb) hr).le
  linarith only [h₁,h₂,h₃]

theorem half (hbp : 0 < b) (hr : 0 < r) (ha : 0 < a) (hb : b < a)
    (h : d * (a + b + r) ≤ a * b) : 2 * d < a := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ a+b+r by positivity)
  nlinarith only [h,mul_pos ha (add_pos (sub_pos.mpr hb) hr)]

theorem move (dp : 0 < d) (ha : 0 < a) (hr : 0 < r)
    (h : 2 * (a + r) * d ≤ a * (O - d)) (hj : O * (β - τ) < d * (v - τ))
    (ht : τ < β) (hd : v - β = r + d) (hf : 2 * d < a) (hs : 2 * (a + r) < v) :
    v * β < (v + a) * τ := by
  have h₁ : 2*(a+r)*(β-τ) < a*(v-β) := by
    apply lt_of_mul_lt_mul_left _ dp.le
    linarith only [mul_le_mul_of_nonneg_right h (sub_pos.mpr ht).le,
      mul_lt_mul_of_pos_left hj ha]
  have hv : 0 < v+a := by linarith
  have h₂ : (v-β)*(v+a) < 2*(a+r)*β := by
    have ht' : 2*(v-β) < 2*r+a := by linarith
    linarith only [mul_lt_mul_of_pos_right ht' (show 0 < v+3*a+2*r by linarith),
      mul_pos (show 0 < 3*a+2*r by positivity) (sub_pos.mpr hs),
      mul_pos (show 0 < 3*a+2*r by positivity) ha]
  apply lt_of_mul_lt_mul_left _ (add_pos ha hr).le
  linarith only [mul_lt_mul_of_pos_left h₁ hv,mul_lt_mul_of_pos_left h₂ ha]

end Bounds

end
end SPR.N8.Five
