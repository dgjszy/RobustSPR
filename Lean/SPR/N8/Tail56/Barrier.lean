import SPR.N8.Five.Roots

/-!
# A cubic inequality for the terminal derivative test
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

private theorem left {t x : ℝ} (ht : 1 / 2 ≤ t) (hx : 0 ≤ x) :
    5 * (1 - t) ^ 2 * x ≤ (1 + t + x) * (t + x) * (x + 2 * t ^ 2) := by
  have a : 0 < t := by linarith
  have b : 0 ≤ t+t^2+2*t^2*(1+2*t)-5*(1-t)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 4*t^2+11 by positivity)]
  linarith only [mul_nonneg b hx,show 0 ≤ (1+t)*t*(2*t^2) by positivity,
    show 0 ≤ (1+2*t+2*t^2)*x^2 by positivity,show 0 ≤ x^3 by positivity]

private theorem right {z x : ℝ} (hz : 1 / 2 ≤ z) (hx : 0 ≤ x) :
    5 * z ^ 2 * (4 * z - 2 + x) ≤ (3 * z + x) * (3 * z + x - 1) * (x + 2 * z ^ 2) := by
  have a : 0 < z := by linarith
  have b : 0 ≤ 18*z^2-26*z+10 := by nlinarith [sq_nonneg (18*z-13)]
  have c : 0 ≤ 12*z^2+2*z-3 := by nlinarith
  linarith only [mul_nonneg (sq_nonneg z) b,mul_nonneg (mul_nonneg a.le hx) c,
    mul_nonneg (show 0 ≤ 6*z-1+2*z^2 by nlinarith) (sq_nonneg x),show 0 ≤ x^3 by positivity]

theorem barrier {b z : ℝ} (h : 2 - z < b) (g : 3 * z < b) :
    5 * z ^ 2 * (b - 2 + z) ≤ b * (b - 1) * (b - 3 * z + 2 * z ^ 2) := by
  rcases le_total z (1/2) with hz|hz
  · linear_combination left (by linarith : 1/2 ≤ 1-z) (sub_nonneg.mpr h.le)
  · linear_combination right hz (sub_nonneg.mpr g.le)

end
end SPR.N8.Tail56
