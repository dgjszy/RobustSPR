import SPR.N9.Spaced.Joint

/-!
# The one price left after eliminating the common ratio
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


variable {B : Data} (I : Interp B)


theorem joint (hu : B.v < 2 * B.u) (hy : 2 * (B.y - B.v) < B.v) :
    I.Ω * B.u * B.v ≤ I.β * B.x * B.y + 4 * base I := by
  have ha := sub_pos.mpr B.vy
  have hb := sub_pos.mpr B.vx
  have hx : 2 * (B.x - B.v) < B.v := by linarith only [hy,B.xy]
  have he : 4 * ((B.y - B.v) * (B.x - B.v)) ≤ B.x * B.y := by
    linarith only [mul_le_mul hy.le hx.le (mul_pos zero_lt_two hb).le B.vpos.le,
      mul_le_mul B.vx.le B.vy.le B.vpos.le B.xpos.le]
  have hf : B.x * B.y ≤ (2 * B.v) * (2 * B.v) := mul_le_mul (by linarith only [hx,B.vpos])
    (by linarith only [hy,B.vpos]) B.ypos.le (mul_pos zero_lt_two B.vpos).le
  have hw : I.β * B.x * B.y + 4 * base I ≤ 4 * B.v ^ 3 := by
    unfold base
    linarith only [mul_le_mul_of_nonneg_left he (sub_pos.mpr I.bv).le,
      mul_le_mul_of_nonneg_left hf B.vpos.le]
  apply le_of_mul_le_mul_left _ I.zp
  linarith only [totals I hu,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr I.z1)]

theorem square (B : Data) : 4 * B.v * (B.x - B.v) ≤ B.x * B.y := by
  linarith only [sq_nonneg (2 * B.v - B.x),mul_lt_mul_of_pos_left B.xy B.xpos]

end
end SPR.N9.Spaced

