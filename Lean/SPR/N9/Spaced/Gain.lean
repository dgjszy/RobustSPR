import SPR.N9.Spaced.Advance

/-!
# The true quartic cannot support a large radius at high gain
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)


include R

theorem gainSmall (h : B.y ^ 2 ≤ B.L.p) : 2 * I.ζ < 1 := by
  by_contra! hz
  have hs := short R h hz
  have hh := joint I (by linarith only [hs,B.vy]) (by linarith only [hs,B.uv])
  have ha := mul_pos (sub_pos.mpr B.vy) (sub_pos.mpr I.bv)
  have hb := mul_pos B.xpos B.ypos
  have hg := mul_lt_mul_of_pos_right (ratioLess R h hz) hb
  have hf := mul_le_mul_of_nonneg_right hh (mul_pos B.vpos (mul_pos B.vpos I.bp)).le
  have he := mul_le_mul_of_nonneg_left (square B) (mul_pos I.bp (mul_pos B.vpos ha)).le
  have hw := mul_lt_mul_of_pos_left B.uv (mul_pos (mul_pos (mul_pos (sq_pos_of_pos B.vpos)
    B.upos) I.bp) I.po)
  unfold base at hf
  linarith only [hg,hf,he,hw,(readings R h).2.2]

end
end SPR.N9.Spaced

