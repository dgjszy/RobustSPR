import SPR.N9.Initial.Small

/-!
# Consequences of a single square with a clipped center
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Front

variable {B : Data} (Z : Front B)


include Z

theorem spacings (hm : B.L.m < 0) (hd : B.L.p < B.L.m ^ 2) :
    B.y < 3 * B.c ∧ 8 * (B.y - B.v) < 5 * B.v ∧ B.y * (B.v - B.L.m) < B.L.val B.v := by
  have h := Z.square hm hd
  have hv := sub_pos.mpr B.vy
  have hy := sub_pos.mpr Z.by'
  refine ⟨?_,?_,?_⟩
  · have hh : B.y - Z.b < B.a + Z.b := by
      by_contra! hn
      linarith only [h,pow_le_pow_left₀ (add_pos B.apos Z.bp).le hn 2,
        mul_pos (sub_pos.mpr Z.ab) hy]
    linarith only [hh,Z.ab,Z.bc]
  · have hz : B.y * (B.y - B.v) < B.v ^ 2 := by
      linarith only [h,mul_pos B.apos Z.bp,mul_pos B.ypos (sub_pos.mpr Z.sum),
        pow_le_pow_left₀ (add_pos B.apos Z.bp).le Z.sum.le 2]
    by_contra! hl
    linarith only [hz,mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ 8 * B.y + 5 * B.v by linarith only [B.ypos,B.vpos]),sq_nonneg B.v]
  · unfold Pair.val quad
    linarith only [Z.constant hm hd,mul_neg_of_neg_of_pos hm B.ypos]

end Front

end
end SPR.N9.Initial

