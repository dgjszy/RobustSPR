import SPR.N9.BothValues.Residual

/-!
# Cancel the common units in the joint price comparison
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)

open FifthBox

theorem swap :
    unit C * rise C C.π < D C * B C := by
  have hd : rise C C.π < D C := by
    have h : unit C = D C+Z C := rfl
    have he : span C = P C+Z C := rfl
    linarith only [h,he,rise_low C,Ppos C]
  have hr : B C = rise C C.π + Z C := by unfold B rise;ring
  have hu : unit C = D C+Z C := rfl
  rw [hu,hr]
  linarith only [mul_lt_mul_of_pos_right hd (Zpos C)]

theorem both_sides :
    unit C * span C * drop C C.O * (D C-weakH C) * (D C-right C.O C.v) <
    residualF C * (D C-P C) * (D C+B C)^2 * (P C-right C.O C.v) := by
  have ho := drop_pos C (vO C)
  have hm := mul_pos (sub_pos.mpr (hk C)) (sub_pos.mpr (ok C))
  have hb := mul_pos (Dpos C) (core_pos C)
  apply lt_of_mul_lt_mul_left _ (rise_pos C (πpos C) (πv C)).le
  linarith only [mul_lt_mul_of_pos_right (paired C) (sub_pos.mpr (o_lt C)),
    mul_lt_mul_of_pos_right (swap C) (mul_pos (mul_pos (span_pos C) ho) hm),
    mul_lt_mul_of_pos_right (above C) (mul_pos hb hm)]

namespace Units
variable {C : Layout} {p : Point} {q z : ℝ} (m : Units C p q z)
include m

theorem inner_units :
    unit C*span C*(unit C*(1+p.a*p.h-p.a*p.K q))*(D C-right C.O C.v) <
      p.paid q z * (D C-P C) * (D C+B C)^2 * (P C-right C.O C.v) := by
  have hu := mul_pos (unit_pos C) (span_pos C)
  have ho := drop_pos C (vO C)
  have hp := mul_pos (mul_pos (sub_pos.mpr (pk C))
    (pow_pos (add_pos (Dpos C) (core_pos C)) 2)) (sub_pos.mpr (o_lt C))
  apply lt_of_mul_lt_mul_left _ ho.le
  linarith only [both_sides C,mul_lt_mul_of_pos_right m.pay hp,
    mul_lt_mul_of_pos_right m.penalty (mul_pos (mul_pos hu ho) (sub_pos.mpr (ok C)))]

theorem inner : 1+p.a*p.h < p.a*p.K q + p.offer*p.paid q z := by
  have h := m.inner_units
  rw [m.G₆,m.G₄,m.G₃,m.G₂,m.t] at h
  rw [← sub_lt_iff_lt_add',Point.offer,div_mul_eq_mul_div,lt_div_iff₀
    (sub_pos.mpr p.aol)]
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos (pow_pos (unit_pos C) 4) p.ap) p.lp).le
  linarith only [h]

theorem reading : p.Reading q z :=
  ⟨m.positive,m.small_z,m.order_q,m.small_q,m.deficit,m.available,m.outer,m.inner⟩

end Units

end
end SPR.N9.BothValues
