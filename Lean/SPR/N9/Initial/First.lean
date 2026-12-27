import SPR.N9.Initial.Front

/-!
# The raw initial chord controls the constant without differentiation
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Front

variable {B : Data} (Z : Front B)


theorem bp : 0 < Z.b := B.apos.trans Z.ab
theorem by' : Z.b < B.y := Z.bc.trans (B.cu.trans B.uy)
include Z in
theorem tp : 2 * B.τ < B.c := by
  have hs := Z.sum.trans B.vy
  have hl : 2 * B.τ < Z.b := by
    apply lt_of_mul_lt_mul_left _ B.ypos.le
    linarith only [Z.prod,mul_lt_mul_of_pos_right hs Z.bp,
      mul_lt_mul_of_pos_left Z.ab Z.bp]
  exact hl.trans Z.bc

theorem basic : (B.y - (B.a + Z.b)) * (B.a + Z.b - 2 * B.L.m) + B.a * Z.b < B.L.p := by
  have h := Z.fall
  unfold Pair.val quad at h
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr Z.ab).le
  linarith only [h]

theorem largeNeg (hm : B.L.m < 0) (hd : B.L.p < B.L.m ^ 2) :
    2 * (B.y - (B.a + Z.b)) < -B.L.m := by
  apply lt_of_mul_lt_mul_left _ (neg_pos.mpr hm).le
  linarith only [Z.basic,hd,mul_pos (sub_pos.mpr (Z.sum.trans B.vy))
    (add_pos B.apos Z.bp),mul_pos B.apos Z.bp]

include Z in
theorem constant (hm : B.L.m < 0) (hd : B.L.p < B.L.m ^ 2) :
    (B.y - B.v) * (B.v - 2 * B.L.m) < B.L.p := by
  have hs : 0 < B.a + Z.b + B.v - 2 * B.L.m - B.y := by
    linarith only [Z.largeNeg hm hd,hm,B.vpos]
  linarith only [Z.basic,mul_pos (sub_pos.mpr Z.sum) hs,mul_pos B.apos Z.bp]

end Front

end
end SPR.N9.Initial

