import SPR.N9.SecantPins.Odd

/-!
# The exact terminal identity and the resulting necessary charge
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def leftTerm := grow C C.a C.δ * grow C C.b C.δ * fall C C.q C.δ

def pressure := C.W true C.v * (-(C.H false).eval C.v)
def demand := (C.F false).eval C.v * (C.H false).eval C.δ

theorem press_pos : 0 < pressure C := mul_pos (C.Wpos true C.zero_v) (Hv C)
theorem need_pos : 0 < demand C := mul_pos (Fv_pos C) (Hδ C)

theorem end_eq :
    pressure C * (leftTerm C * toEnd C C.p)^2 =
      demand C * (grow C C.c C.δ * toEnd C C.d * toEnd C C.j) := by
  have he := Band.transfer C C.δ
  rw [actual,Fzero,mul_zero,add_zero,odd,fac,end_fall C (vp C)] at he
  apply mul_left_cancel₀ C.Xpos.ne'
  unfold pressure demand leftTerm
  linear_combination
    (C.H false).eval C.v * he -
    (C.H false).eval C.δ * (grow C C.c C.δ * toEnd C C.d * toEnd C C.j) * C.up_four.2.2

theorem at_end :
    demand C * remote C < pressure C * ((leftTerm C)^2 * toEnd C C.y) := by
  have hp := end_pos C (vp C) (pδ C)
  have h₁ := mul_lt_mul_of_pos_left (gain_odd C) (need_pos C)
  rw [← end_eq] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (before C C.vy (yp C)).le
    (mul_nonneg (press_pos C).le (sq_nonneg (leftTerm C)))
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hp.le]

end
end SPR.N9.SecantPins
