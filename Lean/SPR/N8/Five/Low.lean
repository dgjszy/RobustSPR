import SPR.N8.Five.Scale
import SPR.N8.Five.Ordinary

/-!
# Upper and lower bounds for the normalized quadratic value
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem small : I.ζ * B.L.val B.v < B.v * R.Y := by
  apply lt_of_mul_lt_mul_left _ (sq_pos_of_pos (sub_pos.mpr B.τv)).le
  have hh := mul_lt_mul_of_pos_right (sub_lt_sub_left I.tb B.v) (sub_pos.mpr R.fv)
  have hg := mul_lt_mul_of_pos_left (sub_lt_self B.v R.pf) (sub_pos.mpr B.τv)
  have hl := mul_lt_mul_of_pos_right (hh.trans hg) (sub_pos.mpr R.gv)
  have hr := mul_lt_mul_of_pos_left (sub_lt_sub_left R.tg B.v)
    (mul_pos (sub_pos.mpr B.τv) B.vpos)
  linarith only [R.normalize,mul_lt_mul_of_pos_right (hl.trans hr) R.yPos]

theorem large (hq : B.y * I.Ω ≤ B.L.p) :
    B.v * (2 * (B.y - B.v) + (B.v - B.u)) < I.ζ * (B.L.p - B.u * B.v) := by
  linarith only [mul_lt_mul_of_pos_left I.large B.ypos,mul_le_mul_of_nonneg_left hq I.zp.le,
    sq_nonneg (B.y-B.v),mul_nonneg (mul_pos B.vpos (add_pos B.ypos B.upos)).le
      (sub_nonneg.mpr I.z1)]

end Coordinates

end
end SPR.N8.Five
