import SPR.N9.SecantPins.Budget

/-!
# Upper bound for the remaining scalar quadratic on the allowed range
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def peak (a m : ℝ) :=
  if m ≤ a then a*m/2 else if 4 ≤ a+m then a+m-2 else (a+m)^2/8

theorem clip {z a m : ℝ} (h₁ : z < 1) (hm : 2 * z < m) :
    (a+m-2*z)*z ≤ peak a m := by
  unfold peak
  split
  next h =>
    linarith only [mul_nonneg (sub_pos.mpr hm).le
      (sub_nonneg.mpr ((hm.trans_le h).le))]
  split
  next h =>
    have he : 0 < a+m-2*(1+z) := by linarith only [h,h₁]
    linarith only [mul_pos (sub_pos.mpr h₁) he]
  linarith only [sq_nonneg (a+m-4*z)]

def cap := baseB C * peak (baseA C) (money C)

theorem limit : leftTerm C < cap C := (quadratic C).trans_le
  (mul_le_mul_of_nonneg_left (clip (less_one C) (z_small C)) (bpos C).le)

/-- Only v, y, the two true axes and the ordinary width remain.
The shifted leading coefficients are unrestricted. -/
theorem required : demand C * remote C < pressure C * ((cap C)^2 * toEnd C C.y) := by
  have hp : 0 < leftTerm C := mul_pos (mul_pos
    (growing C (av C) (vδ C)) (growing C (bv C) (vδ C))) (positive C)
  apply (at_end C).trans_le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le (limit C).le 2) (end_pos C C.vy (yδ C)).le) (press_pos C).le

end
end SPR.N9.SecantPins
