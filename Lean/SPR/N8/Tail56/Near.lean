import SPR.N8.Tail56.High

/-!
# Sharp control of the relative distance to y
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

include R

theorem near (hs : B.L.m * B.v ≤ B.L.p) (hm : 0 < B.H.eval B.m)
    (hq : B.v ^ 2 ≤ B.L.p) : (B.m - B.y) * B.l < B.y * B.m := by
  have ht := (middleOnly R hs hq).2.1
  rw [mid,div_lt_div_iff₀ (mul_pos (sub_pos.mpr B.τv) (sub_pos.mpr I.bu)) R.yPos] at ht
  have hy := sub_pos.mpr (B.τx.trans B.xy)
  have hh : (I.β-B.τ)/((B.u-B.τ)*(B.v-B.τ)) < 1/(B.l-B.τ) := by
    rw [div_lt_div_iff₀ (mul_pos (sub_pos.mpr B.τu) (sub_pos.mpr B.τv))
      (sub_pos.mpr (B.τv.trans B.vl))]
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
    linarith only [ht,mul_lt_mul_of_pos_right (length R)
      (mul_pos (sub_pos.mpr B.uv) (sub_pos.mpr I.tb))]
  have he := (across I hm).trans (mul_lt_mul_of_pos_left hh hy)
  rw [← mul_div_assoc,div_lt_div_iff₀ (sub_pos.mpr B.vm)
    (sub_pos.mpr (B.τv.trans B.vl))] at he
  linarith only [he,mul_pos B.τp (sub_pos.mpr B.vy),mul_pos B.ypos B.vpos]

end
end SPR.N8.Tail56
