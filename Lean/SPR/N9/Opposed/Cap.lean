import SPR.N9.Opposed.Shift

/-!
# Three scalar upper envelopes for the last two ratios
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Window

variable (h : Window)


theorem curve :
    (1+h.K)*(1+h.Z)*(27*h.n^4) < 4*(1+h.n)^6 := by
  have hk : 27*(1+h.p)*(h.n-h.p)^2 ≤ 4*(1+h.n)^3 := by
    linarith only [mul_nonneg (sq_nonneg (h.n-2-3*h.p))
      (show 0 ≤ 4*h.n+1-3*h.p by linarith only [h.pn,h.np])]
  linarith only [h.extra,mul_le_mul_of_nonneg_left hk (pow_pos (add_pos one_pos h.np) 3).le]

theorem limit {d : ℝ} (hh : 4 * (1 + h.n) ^ 6 ≤ (1 + 2 * h.n + d) * (27 * h.n ^ 4)) :
    h.K+h.Z < 2*h.n+d := by
  apply lt_of_mul_lt_mul_right _ (mul_pos (by norm_num : (0:ℝ)<27) (pow_pos h.np 4)).le
  linarith only [h.curve,hh,mul_pos (mul_pos h.Rp h.zp) (pow_pos h.np 4)]

theorem six (he : h.n ≤ 6) : h.K+h.Z < 2*h.n+1/2 := by
  apply h.limit
  have hp := h.np
  have h₁ := mul_nonneg (sub_nonneg.mpr h.strong.le) (sub_nonneg.mpr he)
  linarith only [mul_nonneg h₁ (show 0 ≤ 4*h.n^4+10*h.n^3+47/2*h.n^2+75*h.n+246
    by positivity),he]

theorem seven (he : h.n ≤ 7) : h.K+h.Z < 2*h.n+3/2 := by
  apply h.limit
  have hp := h.np
  have h₁ := mul_nonneg (sub_nonneg.mpr h.strong.le) (sub_nonneg.mpr he)
  have h₂ : 0 ≤ 4*h.n^4+14*h.n^3+69/2*h.n^2+135/2*h.n-327/2 := by
    have h₃ : 0 < 4*h.n^4+14*h.n^3+69/2*h.n^2 := by positivity
    linarith only [h₃,h.strong]
  linarith only [mul_nonneg h₁ h₂,h.strong]

theorem nine (he : h.n ≤ 9) : h.K+h.Z < 2*h.n+4 := by
  apply h.limit
  have hp := h.np
  have h₁ := mul_nonneg (sub_nonneg.mpr h.strong.le) (sub_nonneg.mpr he)
  have h₂ : 0 ≤ 4*h.n^4+22*h.n^3+67*h.n^2+159*h.n-285 := by
    have h₃ : 0 < 4*h.n^4+22*h.n^3+67*h.n^2 := by positivity
    linarith only [h₃,h.strong]
  linarith only [mul_nonneg h₁ h₂,h.strong]

end Window

end
end SPR.N9.Opposed

