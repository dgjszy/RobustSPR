import SPR.N9.Trident.Cost

/-!
# The same endpoint cap for cubic and Laurent widths
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


variable {B : Data} (I : Interp B)

open Spaced


theorem budget :
    (1 - I.ζ) * B.v ^ 2 + (I.ζ * (I.Ω + B.u + B.v - I.ρ) - (I.β + B.x + B.y)) * B.v <
      (B.y - B.v) ^ 2 := by
  have h := I.atV
  rw [eval_eq_sum_range' (x := B.v) (p := B.D)
    (show B.D.natDegree < 5 from Nat.lt_succ_of_le B.dw.degree)] at h
  norm_num [Finset.sum_range_succ,cubic I,top I] at h
  apply lt_of_mul_lt_mul_left _ (mul_pos I.wp (sq_pos_of_pos B.vpos)).le
  have hx := mul_pos (mul_pos (mul_pos I.wp B.vpos) (sub_pos.mpr B.vy))
    (mul_pos (sub_pos.mpr B.xy) (sub_pos.mpr I.bv))
  have hy := mul_pos (mul_pos (mul_pos I.wp B.vpos) I.bp) (sq_pos_of_pos (sub_pos.mpr B.vy))
  linarith only [h,hx,hy,B.dw.coeff 0,mul_nonneg (B.dw.coeff 1) B.vpos.le,
    mul_nonneg (B.dw.coeff 2) (sq_nonneg B.v)]

theorem width : (1 - I.ζ) * B.v ^ 2 < (B.y - B.v) ^ 2 :=
  lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr I.second) B.vpos.le)) (budget I)

theorem cap :
    I.ζ * (I.Ω - B.v) * B.v ≤ 2 * (B.y - B.v) * B.v + 4 * (B.y - B.v) ^ 2 := by
  linarith only [diff I,budget I,width I,mul_lt_mul_of_pos_right B.xy B.vpos,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr I.z1) (sub_pos.mpr B.uv).le) B.vpos.le]

end
end SPR.N9.Trident

