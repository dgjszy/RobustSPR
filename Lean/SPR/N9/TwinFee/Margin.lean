import SPR.N9.TwinFee.Unsplit

/-!
# Uniform margin from the displaced pole on the interval b ≤ 1/16
-/
namespace SPR.N9.TwinFee
noncomputable section

variable {b x k h : ℝ}

theorem target (hb : 0 ≤ b) (hs : b ≤ 1 / 16)
    (hx : 0 ≤ x) (hr : x ≤ 1) (hk : 0 ≤ k) (hl : k ≤ 1) :
    (1 + b * x)^2 * (1 + k * b) ≤ 1 + b * (2 * x + k + 7 * b / 2) := by
  have x2 : x^2 ≤ 1 := by nlinarith
  have xk : x * k ≤ 1 := mul_le_one₀ hr hk hl
  have h₁ : x^2 * (1 + k * b) ≤ 17 / 16 := by
    have h₂ : k * b ≤ 1 / 16 := (mul_le_of_le_one_left hb hl).trans hs
    nlinarith only [h₂,mul_le_mul_of_nonneg_right x2 (show 0 ≤ 1 + k * b by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (show x^2 * (1 + k * b) +
    2 * (x * k) ≤ 7 / 2 by linarith only [h₁,xk]) (sq_nonneg b)]

theorem margin (hb : 0 ≤ b) (hs : b ≤ 1 / 16) (hx : 0 ≤ x)
    (hr : x ≤ 1) (hl : k ≤ 1) (hh : 0 ≤ h) :
    2*x + k + 7 * b / 2 - h ≤
      (1 - b) * (1 + k + x + (1 - 2 * h)*x/(2*(1 + b))) := by
  have h₀ : 0 ≤ 1 - b := by linarith
  have h₁ : 7 * x / 16 - h ≤ (1 - 2 * h)*x/(2*(1 + b)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hs hx,hx,
      mul_le_mul_of_nonneg_left hr hh,mul_nonneg hh hb]
  have h₂ : 1 + k + x + 7 * x / 16 - h ≤ 7/2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left h₁ h₀,
    mul_le_mul_of_nonneg_left h₂ hb,hr,hs]

end
end SPR.N9.TwinFee
