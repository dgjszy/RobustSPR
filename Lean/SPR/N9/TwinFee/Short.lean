import SPR.N9.TwinFee.Margin

/-!
# A single inequality for the two Newton fees at short distance
-/
namespace SPR.N9.TwinFee
noncomputable section

variable {b x k h : ℝ}

theorem absorb (hb : 0 < b) (hs : b ≤ 1 / 16) (hh : 0 ≤ h) (hg : h ≤ 1)
    {A R : ℝ} (ha : 1 ≤ A) (hr : A - b * h ≤ R) :
    (1 + 2 * h) * (1 + h) * A ≤ (1 + h / b) * R := by
  have ht : h / b ≥ 16 * h := by
    rw [ge_iff_le, le_div_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left hs hh]
  have h₀ : h * b ≤ h := mul_le_of_le_one_right hh (by linarith)
  have h₁ : h^2 ≤ h := by nlinarith
  have h₂ : (1 + 2 * h) * (1 + h) + 2 * h ≤ 1 + h / b := by linarith
  have h₃ : (1 + h / b) * (b * h) ≤ 2 * h := by
    rw [add_mul,one_mul,← mul_assoc (h / b),div_mul_cancel₀ _ hb.ne']
    linarith only [h₀,h₁]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ A by linarith),
    mul_le_mul_of_nonneg_left ha hh,h₃]

/-- Both k = 0 and k = 1 are used. The estimate works for intermediate k. -/
theorem short (hb : 0 < b) (hs : b ≤ 1 / 16) (hx : 0 ≤ x) (hr : x ≤ 1)
    (hk : 0 ≤ k) (hl : k ≤ 1) (hh : 0 ≤ h) (hg : h ≤ 1) :
    (1 + 2 * h) * (1 + h) * ((1 + b * x)^2 * (1 + k * b)) ≤
    (1 + h / b) * (1 + (1 - b) * b *
      (1 + k + x + (1 - 2 * h) * x / (2 * (1 + b)))) := by
  apply absorb hb hs hh hg
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀
      (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))
  have h₀ := target hb.le hs hx hr hk hl
  have h₁ := margin hb.le hs hx hr hl hh
  linarith only [h₀,mul_le_mul_of_nonneg_left h₁ hb.le]

end
end SPR.N9.TwinFee
