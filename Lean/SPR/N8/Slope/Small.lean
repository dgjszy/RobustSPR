import SPR.N8.Tail66.Large
import SPR.N8.Slope.Axis

/-!
# A residual with nonpositive discriminant has a small constant
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Five

namespace Axis

variable {B : Data} (F : Axis B)

open Tail66

include F

theorem small (hq : B.L.m ^ 2 ≤ B.L.p) : B.L.p < B.y ^ 2 := by
  by_contra! h
  obtain ⟨hz,hm⟩ := largeCase F.R h
  obtain ⟨he,hu⟩ := separation F.I hz
  have hp : 0 < B.L.p-B.u*B.v := by
    nlinarith only [h,mul_lt_mul_of_pos_right B.uv B.vpos,
      mul_pos (sub_pos.mpr B.vy) (add_pos B.ypos B.vpos)]
  have hs := (readings F.R h).1
  unfold Twin.Pair.val Twin.quad at hs
  have ht : 0 < 2*B.y-B.u := by linarith only [B.uy,B.ypos]
  have hi : 0 < (2*B.y-B.u)*B.y-B.u*B.v := by
    linarith only [mul_pos (sub_pos.mpr B.uy) B.ypos,mul_pos (sub_pos.mpr B.vy) B.upos]
  have hn := mul_nonneg ht.le (sq_nonneg (B.L.m+B.y))
  linarith only [hs,mul_lt_mul_of_pos_left (he.trans_le F.R.yLe) hp,
    mul_le_mul_of_nonneg_left hq ht.le,hn,mul_pos hi (sub_pos.mpr hm),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (B.y+B.v)),
    mul_pos (mul_pos B.ypos B.vpos) (sub_pos.mpr B.uv),
    mul_nonneg (sq_nonneg (B.y-B.v)) (add_pos B.ypos B.vpos).le]

end Axis

end
end SPR.N8.Slope
