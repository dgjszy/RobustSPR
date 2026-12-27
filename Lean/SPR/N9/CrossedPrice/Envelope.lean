import SPR.N9.CrossedPrice.Width
import SPR.N9.Origin.Translate

/-!
# A chord in the fourth power of the distance

For one translated width, use the tangent in the variable t⁴ at the
late location and the nonnegative Taylor coefficients at the early one.
Both inequalities are equalities on constants and pure fourth powers.
-/
namespace SPR.N9.CrossedPrice
noncomputable section
open Polynomial SPR.N8

variable {A B h r x z L C D : ℝ} {W : ℝ[X]}

def rest (W : ℝ[X]) (h : ℝ) := 4 * W.eval h - h * W.derivative.eval h

theorem origin_cost (hw : Middle.Width W) (hh : 0 < h) (hb : 2 ≤ B) :
    4 * (B * W.eval 0 + h * W.derivative.eval 0) ≤ B * rest W h := by
  have hd := hw.degree
  have hd' := W.natDegree_derivative_le
  unfold rest
  rw [eval_eq_sum_range' (show W.natDegree < 5 by omega),
    eval_eq_sum_range' (show W.derivative.natDegree < 4 by omega),
    eval_eq_sum_range' (show W.natDegree < 5 by omega),
    eval_eq_sum_range' (show W.derivative.natDegree < 4 by omega)]
  norm_num [Finset.sum_range_succ, coeff_derivative]
  have h₁ := hw.coeff 1
  have h₂ := hw.coeff 2
  have h₃ := hw.coeff 3
  have h₄ : 0 < B := by linarith only [hb]
  linarith only [mul_nonneg (show 0 ≤ 3 * B - 4 by linarith only [hb]) (mul_nonneg h₁ hh.le),
    mul_nonneg h₄.le (mul_nonneg h₂ (sq_nonneg h)),
    mul_nonneg h₄.le (mul_nonneg h₃ (pow_nonneg hh.le 3))]

theorem fourth_tangent (hw : Middle.Width W) (hr : 0 < r) (hh : r < h) :
    4 * h ^ 3 * W.eval r ≤ h ^ 3 * rest W h + r ^ 4 * W.derivative.eval h := by
  have hm := Earlier.chord hw.coeff hw.degree hr hh
  unfold Earlier.loss at hm
  unfold rest
  linarith only [hm]

theorem rest_pos (hw : Middle.Width W) (hh : 0 < h) : 0 ≤ rest W h := by
  have h₁ := width_cap hw hh le_rfl
  rw [div_mul_eq_mul_div, le_div_iff₀ hh] at h₁
  unfold rest
  linarith only [h₁]

theorem panel (hw : Middle.Width W) (hr : 0 < r) (hh : r < h)
    (hl : 0 ≤ L) (hc : L ≤ C) (hd : L * r ^ 4 ≤ D * h ^ 4) :
    4 * L * W.eval r ≤ C * rest W h + D * h * W.derivative.eval h := by
  have hp := hr.trans hh
  have hg := hw.slope_nonneg hp
  rw [Middle.slope, le_div_iff₀ (hw.pos _ hp), zero_mul] at hg
  have ha := mul_le_mul_of_nonneg_left (fourth_tangent hw hr hh) hl
  have hb := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (pow_nonneg hp.le 3) (rest_pos hw hp))
  have ht := mul_le_mul_of_nonneg_right hd hg
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  linarith only [ha, hb, ht]

theorem deriv_translate (W : ℝ[X]) (z x : ℝ) :
    (taylor z W).derivative.eval (x - z) = W.derivative.eval x := by
  rw [taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero,
    one_mul,← taylor_apply, Origin.moved]

end
end SPR.N9.CrossedPrice
