import SPR.N9.Bend.Head

/-!
# Simultaneous bounds for all four nonnegative powers
-/

namespace SPR.N9.Bend

noncomputable section


namespace Cost
variable {x n s d : ℝ}

theorem charge (hx : 0 < x) (hu : x < 1) (he : x * s = 3 / 4)
    (hn : 0 < n) (hn' : n ≤ 1 / 2) (hs : 1 < s) (hd : 0 < d) (hd' : d < 1)
    {k : ℕ} (hk : k ≤ 3) (hh : 0 < k * n + d - s) :
    4 * (1 - x) ^ 2 * (k * n + d - s) ≤ x * (1 + n * x) ^ k * (1 + d * x) := by
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have h₁ : k * n ≤ 3 / 2 := by linarith only [mul_le_mul_of_nonneg_right hk' hn.le,hn']
  have h₂ : 0 < 3 / 2 + d - s := by linarith only [h₁,hh]
  have h₃ := three hx hn hn' k hk
  have h₄ : 0 < 1 + x / 2 - x * (3 / 2 + d - s) := by
    linarith only [hu,mul_pos hx (sub_pos.mpr (hd'.trans hs))]
  have h₅ : (1 + x / 2) ^ 3 * (k * n + d - s) ≤ (1 + n * x) ^ k * (3 / 2 + d - s) := by
    have hh' : 0 ≤ (1 + x / 2) ^ 2 := sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_right h₃ h₂.le,
      mul_nonneg (mul_nonneg hh' (sub_nonneg.mpr h₁)) h₄.le]
  have h₆ : (3 / 2 + d - s) * (1 + x) ≤ (3 / 2 + 1 - s) * (1 + d * x) := by
    have hv : 0 < 1 - x * (3 / 2 - s) := by linarith only [hu,mul_pos hx (sub_pos.mpr hs)]
    linarith only [mul_nonneg (sub_nonneg.mpr hd'.le) hv.le]
  apply le_of_mul_le_mul_right _ (show 0 < (1 + x / 2) ^ 3 * (1 + x) by positivity)
  have h₇ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 4 * (1 - x) ^ 2 * (1 + x) by positivity)
  have h₈ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ 4 * (1 - x) ^ 2 * (1 + n * x) ^ k by positivity)
  have h₉ := mul_le_mul_of_nonneg_right (limit hx hu he).le
    (show 0 ≤ (1 + n * x) ^ k * (1 + d * x) by positivity)
  linarith only [h₇,h₈,h₉]

end Cost

end
end SPR.N9.Bend

