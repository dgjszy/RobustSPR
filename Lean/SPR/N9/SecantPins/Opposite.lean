import SPR.N9.SecantPins.Sharing

/-!
# Retaining both sides of the derivative estimate at the inner contact
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def ceiling := forced C + 2*slack C - 2*price C

theorem moving_upper : right C.d C.v < ceiling C := by
  have hh := lt_left C.ca (av C)
  have ha := lt_left (ρa C) (av C)
  have hj : right C.p C.v < right C.j C.v :=
    one_div_lt_one_div_of_lt (sub_pos.mpr (vj C)) (sub_lt_sub_right C.jp _)
  have hp := pP C
  have hq := qQ C
  have hb := Bb C
  have hd := at_pin C
  unfold f g at hd
  unfold P P₀ at hp
  unfold B B₀ at hb
  unfold TwoPrices.Band.Q Q₀ at hq
  unfold ceiling forced
  linarith only [hh,ha,hj,hp,hq,hb,hd]

def travel := C.x-C.v
def excess := ceiling C - right C.k C.v
def ratioD := -fall C C.d C.x

theorem vx : C.v < C.x := C.vd.trans C.dx
theorem xj : C.x < C.j := C.xk.trans (C.kY.trans (C.Yγ.trans ((γy C).trans C.yj)))
theorem travel_pos : 0 < travel C := sub_pos.mpr (vx C)
theorem ratioD_pos : 0 < ratioD C := by
  apply pos_of_mul_pos_right _ (sub_pos.mpr C.vd).le
  unfold ratioD
  linarith only [fall_eq C C.vd C.x,C.dx]

theorem ratioD_upper : ratioD C < travel C * excess C := by
  have h : travel C * right C.k C.v < 1 := by
    rw [TwoPrices.right,mul_one_div,div_lt_one (sub_pos.mpr (vk C))]
    exact sub_lt_sub_right C.xk _
  have he := mul_lt_mul_of_pos_left (moving_upper C) (travel_pos C)
  unfold travel at h he
  unfold ratioD fall travel excess
  linarith only [h,he]

theorem cross_eq :
    frame C C.x * (C.F false).eval C.x * (-(C.H false).eval C.v) =
      (C.F false).eval C.v * (grow C C.c C.x * ratioD C * fall C C.j C.x) *
        (C.H true).eval C.x := by
  have hz : (C.sheet true false).eval C.x = 0 := by
    rw [sheet,taylor_eval,x,sub_add_cancel]
    exact C.five.zero _ _ (by decide) (by decide)
  have hv : C.Vw.eval C.x =
      C.Vw.eval C.v * (grow C C.c C.x * fall C C.d C.x * fall C C.j C.x) := by
    rw [C.low,C.low,← grow_eq C (cv C) C.x,← fall_eq C C.vd C.x,
      ← fall_eq C (vj C) C.x]
    ring
  rw [actual,hv,Band.same_weak] at hz
  apply mul_left_cancel₀ C.Xpos.ne'
  unfold ratioD
  linear_combination -(C.H false).eval C.v * hz +
    (grow C C.c C.x * fall C C.d C.x * fall C C.j C.x) *
      (C.H true).eval C.x * C.up_four.2.2

end
end SPR.N9.SecantPins
