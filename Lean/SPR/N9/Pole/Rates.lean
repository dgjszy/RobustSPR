import SPR.N9.Pole.Terms

/-!
# The two logarithmic derivatives in the tangent expansion
-/

namespace SPR.N9.Pole

open Polynomial

noncomputable section


variable {p : ℝ[X]} {a b c d u v w y j e n r K : ℝ}

namespace Expansion

variable (H : Expansion p a y e n r)
include H

theorem at_y (hy : 0 < y) (ha : a < y) (hn : 0 < n) :
    p.derivative.eval y / p.eval y = 1/y + 2/(y-a) - r/n := by
  have h : p.derivative.eval y = n * (y-a)^2 + 2 * y * (y-a) * n - r*y*(y-a)^2 := by
    conv => lhs; rw [H.parts]
    simp [rest,main,derivative_mul]
    ring
  rw [h,← H.last]
  have hp := sub_pos.mpr ha
  field_simp

theorem final_rate (ha : 0 < a) (hc : a < c) (hy : c < y)
    (hp : 0 < p.eval y) (hz : n + r * (y - c) ≤ 0) :
    1/y + 8/(3*(y-a)) < p.derivative.eval y / p.eval y := by
  have hy' := (ha.trans hc).trans hy
  have hn : 0 < n := pos_of_mul_pos_left (pos_of_mul_pos_left (H.last.trans_gt hp) hy'.le)
    (sq_nonneg _)
  have hr := neg_of_mul_neg_left (by linarith only [hz,hn] : r * (y - c) < 0)
    (sub_pos.mpr hy).le
  rw [H.at_y hy' (hc.trans hy) hn]
  have h₁ : r/n < -(1/(y-a)) := by
    rw [← neg_div,div_lt_div_iff₀ hn (sub_pos.mpr (hc.trans hy))]
    linarith only [hz,mul_neg_of_neg_of_pos hr (sub_pos.mpr hc)]
  have h₃ := one_div_pos.mpr (sub_pos.mpr (hc.trans hy))
  rw [div_mul_eq_div_div]
  simp only [div_eq_mul_inv] at h₁ h₃ ⊢
  linarith only [h₁,h₃]

end Expansion

theorem start (ha : 0 < a) (hu : a < u) (hy : u < y) (hj : y < j)
    (hp : 0 < p.eval a)
    (ht : 1 / a + (1 / (u - a) - 1 / (j - a)) < p.derivative.eval a / p.eval a) :
    value p y a < (u-a) * slope p y a := by
  have h₁ := sub_pos.mpr hu
  have h₂ := sub_pos.mpr (hu.trans hy)
  have h₃ := div_lt_div_of_pos_left (zero_lt_one' ℝ) h₂ (sub_lt_sub_right hj a)
  have h₄ : 1/(u-a) < p.derivative.eval a / p.eval a - 1/a + 2/(y-a) := by
    simp only [div_eq_mul_inv] at ht h₃ ⊢
    linarith only [ht,h₃,inv_pos.mpr h₂]
  have he : slope p y a = value p y a *
      (p.derivative.eval a / p.eval a - 1/a + 2/(y-a)) := by
    rw [slope,value,eval_poles,poles]
    simp only [derivative_mul,eval_add,eval_mul,derivative_X,one_mul,
      derivative_X_sub_C_sq,eval_pow,eval_sub,eval_X,eval_C]
    field_simp
    ring
  have hv := div_pos hp (poles_pos ha (hu.trans hy))
  rw [he,mul_left_comm]
  exact lt_mul_of_one_lt_right hv ((div_lt_iff₀' h₁).mp h₄)

end
end SPR.N9.Pole

