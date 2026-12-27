import SPR.N9.Spaced.Beyond
import SPR.N9.Spaced.Gain

/-!
# A large constant forces two distinct negative zeros
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)


include R

theorem largeCase (h : B.y ^ 2 ≤ B.L.p) :
    2 * I.ζ < 1 ∧ B.u ≤ B.y - B.v ∧ B.L.m < -B.y ∧ B.L.p < B.L.m ^ 2 := by
  have hz := gainSmall R h
  obtain ⟨he,hu⟩ := beyond I hz
  have hp : 0 < B.L.p - B.u * B.v := by
    nlinarith only [h,mul_lt_mul_of_pos_right B.uv B.vpos,
      mul_pos (sub_pos.mpr B.vy) (add_pos B.ypos B.vpos)]
  have ho := he.trans_le R.yLe
  have hs := (readings R h).1
  unfold Pair.val quad at hs
  have hw := wide B.upos B.uv hu
  have hr : (B.L.m + B.y) * B.v < B.y ^ 2 - B.L.p := by
    apply lt_of_mul_lt_mul_left _ B.upos.le
    linarith only [hs,hw,mul_lt_mul_of_pos_left ho hp,
      mul_nonneg (show 0 ≤ 2 * B.y - 4 * B.u by linarith only [hu,B.uv]) (sub_nonneg.mpr h)]
  have hn : B.L.m < -B.y := by
    apply lt_of_mul_lt_mul_right _ B.vpos.le
    linarith only [hr,h]
  refine ⟨hz,hu,hn,?_⟩
  linarith only [hr,sq_nonneg (B.L.m + B.y),mul_neg_of_neg_of_pos
    (show B.L.m + B.y < 0 by linarith only [hn])
    (show 0 < 2 * B.y - B.v by linarith only [B.ypos,B.vy])]

end
end SPR.N9.Spaced

