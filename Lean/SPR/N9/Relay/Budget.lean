import SPR.N9.Relay.Index

/-!
# A possible nonzero constant width has the correct sign
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial Normal Fall Bands Ratio

namespace Rows

variable (T : Rows)


private theorem aux : T.U ≤ (1-T.r/T.s)*(1-T.r/T.h)*(1-T.r/T.l)*(1-0) := by
  have h₁ := sub_pos.mpr ((div_lt_one T.dp).mpr T.rd)
  have h₂ := sub_pos.mpr ((div_lt_one T.jp').mpr T.rj)
  have h₃ := sub_pos.mpr ((div_lt_one T.zp).mpr T.rz)
  have hs := sub_pos.mpr ((div_lt_one T.sp).mpr T.F.rs)
  have hh := sub_pos.mpr ((div_lt_one T.hp).mpr T.rh)
  have hl := sub_pos.mpr ((div_lt_one T.lp').mpr T.rl)
  have h₄ := sub_le_sub_left (div_lt_div_of_pos_left T.rp T.cp T.F.cs).le 1
  have h₅ := sub_le_sub_left (div_lt_div_of_pos_left T.rp T.dp
    (T.F.dk.trans T.F.kh)).le 1
  have h₆ := sub_le_sub_left (div_lt_div_of_pos_left T.rp T.jp' T.F.jl).le 1
  have h₇ := sub_le_sub_left (div_pos T.rp T.zp).le 1
  exact mul_le_mul (mul_le_mul (mul_le_mul h₄ h₅ h₁.le hs.le) h₆ h₂.le (mul_pos hs hh).le)
    h₇ h₃.le (mul_pos (mul_pos hs hh) hl).le

theorem budget : 0 ≤ T.cells.late^2+(2*T.cells.lateSum-T.rate)*T.U := by
  have h₁ := Bound.start (div_pos T.rp T.sp).le
    (div_lt_div_of_pos_left T.rp T.ap T.F.as) ((div_lt_one T.ap).mpr T.F.ra)
  have h₂ := Bound.start (div_pos T.rp T.hp).le
    (div_lt_div_of_pos_left T.rp T.bp (T.bc.trans (T.F.cv.trans T.F.vh)))
    ((div_lt_one T.bp).mpr T.rb)
  have h₃ := Bound.start (div_pos T.rp T.lp').le
    (div_lt_div_of_pos_left T.rp T.wp (T.wy.trans (T.yj.trans T.F.jl)))
    ((div_lt_one T.wp).mpr T.rw')
  have h₄ := Bound.start le_rfl (div_pos T.rp T.yp') ((div_lt_one T.yp').mpr T.ry)
  have h := (((h₁.mul h₂).mul h₃).mul h₄).budget T.U_pos T.aux
  have he : T.cells.late = (1-T.r/T.a)*(1-T.r/T.b)*(1-T.r/T.w)*(1-T.r/T.y) := by
    change V (T.r/T.y) (T.r/T.w) (T.r/T.b) (T.r/T.a) = _
    unfold V
    ac_rfl
  rw [he]
  change 0 ≤ _ + (2*S (T.r/T.y) (T.r/T.w) (T.r/T.b) (T.r/T.a)-T.rate)*T.U
  unfold S rate
  convert h using 1
  ring

end Rows

end
end SPR.N9.Relay

