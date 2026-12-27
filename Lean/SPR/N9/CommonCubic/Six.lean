import SPR.N9.CommonCubic.Signs

/-!
# The sixth-band measurement from the same interpolated cubic
-/
namespace SPR.N9.CommonCubic
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)

/-- Reading at the sixth pin, where the opposite sheet vanishes. -/
def sixth :=
  pressure C * (fac C C.y)^2 * (right C.y C.v)^3 /
    ((C.F false).eval C.v * (-C.W false C.y))

theorem read_six : scale C * sixth C = rebuilt C (right C.y C.v) := by
  have hv : C.Vw.eval C.y =
      C.Vw.eval C.v * (grow C C.c C.y * fall C C.d C.y * fall C C.j C.y) := by
    rw [C.low,C.low,← grow_eq C (cv C) C.y,← fall_eq C C.vd C.y,← fall_eq C (vj C) C.y]
    ring
  have he := Band.transfer C C.y
  rw [C.up_six.1,hv] at he
  have h : pressure C * (fac C C.y)^2 = (C.F false).eval C.v * (-C.W false C.y) *
      (grow C C.c C.y * fall C C.d C.y * fall C C.j C.y) := by
    apply mul_left_cancel₀ C.Xpos.ne'
    unfold pressure
    linear_combination (C.H false).eval C.v * he +
      C.W false C.y * (grow C C.c C.y * fall C C.d C.y * fall C C.j C.y) * C.up_four.2.2
  have hz : right C.y C.v * (C.y-C.v) = 1 := by
    rw [TwoPrices.right,one_div,inv_mul_cancel₀ (sub_pos.mpr C.vy).ne']
  have hl : grow C C.c C.y * right C.y C.v = right C.y C.v+left C.c C.v := by
    unfold grow
    linear_combination left C.c C.v * hz
  have hr (s : ℝ) : fall C s C.y * right C.y C.v = right C.y C.v-right s C.v := by
    unfold fall
    linear_combination -right s C.v * hz
  rw [← reconstruct]
  congr 1
  rw [sixth,div_eq_iff (mul_ne_zero (Fv_pos C).ne' (neg_ne_zero.mpr
    (C.Wpos false C.zero_y).ne')),h,pulse,← hl,← hr,← hr]
  ring

end
end SPR.N9.CommonCubic
