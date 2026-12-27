import SPR.N9.Revisit.Barrier

/-!
# The reversed interval in ordinary widths, with no weak amplitude left
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

theorem v_eq : C.rate C.v =
    ((C.F false).eval C.v * (C.F true).eval C.v * C.W false C.v) /
      (-C.multiplier C.v * C.W true C.v) := by
  rw [rate,second,residual,C.up_four.1,C.up_four.2.1]
  have he := C.up_four.2.2
  have hn := C.vneg
  have hp := C.Xpos
  have hw := C.Wpos true C.zero_v
  apply (div_eq_div_iff (mul_ne_zero hn.ne (mul_pos hp hw).ne')
    (mul_pos (neg_pos.mpr hn) hw).ne').mpr
  linear_combination -(C.F true).eval C.v * C.W false C.v * C.multiplier C.v *
    C.W true C.v * he

theorem y_eq : C.rate C.y =
    (-(C.H false).eval C.y * (C.H true).eval C.y * C.W true C.y) /
      (C.multiplier C.y * C.W false C.y) := by
  rw [rate,second,residual,C.up_six.1,C.up_six.2.1]
  have he := C.up_six.2.2
  have hn := C.ypos
  have hp := C.Vneg
  have hw := C.Wpos false C.zero_y
  apply (div_eq_div_iff (mul_pos hn (mul_pos (neg_pos.mpr hp) hw)).ne'
    (mul_pos hn hw).ne').mpr
  linear_combination -(C.H false).eval C.y * C.W true C.y * C.multiplier C.y *
    C.W false C.y * he

/-- Both true widths are evaluated twice in the same translated box. -/
theorem physical :
    ((C.F false).eval C.v * (C.F true).eval C.v * C.W false C.v) *
      (C.multiplier C.y * C.W false C.y) ≤
    (-(C.H false).eval C.y * (C.H true).eval C.y * C.W true C.y) *
      (-C.multiplier C.v * C.W true C.v) := by
  have h := C.barrier
  rw [C.v_eq,C.y_eq] at h
  exact (div_le_div_iff₀ (mul_pos (neg_pos.mpr C.vneg) (C.Wpos _ C.zero_v))
    (mul_pos C.ypos (C.Wpos _ C.zero_y))).mp h

end Layout

end
end SPR.N9.Relocate
