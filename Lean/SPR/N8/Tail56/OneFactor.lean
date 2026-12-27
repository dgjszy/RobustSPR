import SPR.N8.Tail56.FiveBound

/-!
# Isolating the middle factor of the comparison
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem major (hs : B.L.m * B.v ≤ B.L.p) :
    ell (B := B)*mid (B := B) I.β < (R.Y+(B.v-B.u))/R.Y := by
  have hh := (div_pos B.upos B.vpos).trans_le (base R hs)
  have ha := mul_pos hh (zero_lt_one.trans (middle I.tb I.bu))
  have hb := lt_mul_of_one_lt_right ha R.frontOne
  exact ((hb.trans (lt_mul_of_one_lt_right (ha.trans hb) (middle R.tg R.gu))).trans_le R.ratio)

theorem isolate (hs : B.L.m * B.v ≤ B.L.p) :
    R.Y * (I.β - B.τ) < 5 * ((B.u - B.τ) * (B.v - B.τ)) := by
  have h := (mul_le_mul_of_nonneg_right (bottom R)
    (zero_lt_one.trans (middle I.tb I.bu)).le).trans_lt (major R hs)
  rw [mid,← mul_div_assoc,div_lt_div_iff₀
    (mul_pos (sub_pos.mpr B.τv) (sub_pos.mpr I.bu)) R.yPos] at h
  have hh : R.Y*(I.β-B.τ) < (1+deficit B*R.Y)*((B.u-B.τ)*(B.v-I.β)) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
    linarith only [h,mul_nonneg (sq_nonneg (B.v-B.u)) (sub_pos.mpr I.tb).le]
  linarith only [hh,mul_le_mul_of_nonneg_right (five R hs)
    (mul_pos (sub_pos.mpr B.τu) (sub_pos.mpr I.bv)).le,
    mul_pos (sub_pos.mpr B.τu) (sub_pos.mpr I.tb)]

end
end SPR.N8.Tail56
