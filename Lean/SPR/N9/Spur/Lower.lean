import SPR.N9.Spur.Strict
import SPR.N9.Spur.Wide

/-!
# The two lower factors consumed together in the large-radius branch
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)
namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem small : I.gain B.v * B.L.val B.v < B.v * R.Y := by
  apply lt_of_mul_lt_mul_left _ (sq_pos_of_pos (sub_pos.mpr B.τv)).le
  have hh := mul_lt_mul_of_pos_right (sub_lt_sub_left I.tb B.v) (sub_pos.mpr R.fv)
  have hg := mul_lt_mul_of_pos_left (sub_lt_self B.v R.pf) (sub_pos.mpr B.τv)
  have hl := mul_lt_mul_of_pos_right (hh.trans hg) (sub_pos.mpr R.gv)
  have hr := mul_lt_mul_of_pos_left (sub_lt_sub_left R.tg B.v)
    (mul_pos (sub_pos.mpr B.τv) B.vpos)
  linarith only [R.normalize,mul_lt_mul_of_pos_right (hl.trans hr) R.yPos]

theorem large (hq : B.y * I.Ω ≤ B.L.p) :
    B.v * (2 * (B.y - B.v) + (B.v - B.u)) < I.gain B.v * (B.L.p - B.u * B.v) := by
  linarith only [mul_lt_mul_of_pos_left I.large B.ypos,
    mul_le_mul_of_nonneg_left hq (I.gain_pos B.vpos).le,
    mul_le_mul_of_nonneg_right I.baseline.le
      (sub_pos.mpr (mul_lt_mul_of_pos_right (B.uv.trans B.vy) B.vpos)).le,
    sq_nonneg (B.y - B.v),mul_nonneg (mul_pos B.vpos (add_pos B.ypos B.upos)).le
      (sub_nonneg.mpr I.z1)]

end Coordinates

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem origin_bound (hq : B.y * I.Ω ≤ B.L.p) :
    R.f * (B.v + R.Y) < B.u * B.v := by
  have h := (R.bounds hq).2.2
  unfold front at h
  rw [div_lt_div_iff₀ (mul_pos (sub_pos.mpr R.fu) B.vpos) R.yPos] at h
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
  linarith only [h]

include R

theorem combined (hq : B.y * I.Ω ≤ B.L.p) :
    ell (B := B) + mid (B := B) I.β < 1 + (R.Y + (B.v - B.u)) / R.Y := by
  have hl := R.ellOne hq
  have hm := middle I.tb I.bu
  have hp := one_lt_mul_of_lt_of_le hl hm.le
  have ht := one_lt_mul_of_lt_of_le hp R.frontOne.le
  have hs := lt_mul_of_one_lt_right (zero_lt_one.trans ht) (middle R.tg R.gu)
  have hf := lt_mul_of_one_lt_right (zero_lt_one.trans hp) R.frontOne
  linarith only [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hm),hs,hf,R.ratio]

end Coordinates
end
end SPR.N9.Spur

