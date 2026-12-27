import SPR.N8.Tail56.OneFactor
import SPR.N8.Tail56.Distance
import SPR.N8.Tail56.Late

/-!
# Sharper estimates for a residual with large constant term
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

include R

theorem middleOnly (hs : B.L.m * B.v ≤ B.L.p) (hq : B.v ^ 2 ≤ B.L.p) :
    1 < ell (B := B) ∧ mid (B := B) I.β < (R.Y+(B.v-B.u))/R.Y ∧
    (B.L.p - B.u * B.v) * R.Y < B.u * B.L.val B.v := by
  have hp : B.u*B.v < B.L.p := by nlinarith only [hq,mul_lt_mul_of_pos_right B.uv B.vpos]
  have he : 1 < ell (B := B) := by
    rw [ell,one_lt_div (mul_pos R.Lpos B.upos)]
    unfold Twin.Pair.val Twin.quad
    linarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr B.uv)]
  have h := major R hs
  have hm := middle I.tb I.bu
  refine ⟨he,(lt_mul_of_one_lt_left (zero_lt_one.trans hm) he).trans h,?_⟩
  have hh := (lt_mul_of_one_lt_right (zero_lt_one.trans he) hm).trans h
  rw [ell,div_lt_div_iff₀ (mul_pos R.Lpos B.upos) R.yPos] at hh
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
  unfold Twin.Pair.val Twin.quad at hh ⊢
  linarith only [hh]

theorem center (hs : B.L.m * B.v ≤ B.L.p) (hq : B.v ^ 2 ≤ B.L.p)
    (hl : 2 * B.m < B.l) : B.L.m < B.v := by
  have he := (middleOnly R hs hq).2.2
  have hy : B.u < R.Y := by linarith only [length R,hl,B.vm,B.uv]
  have hv : B.u*B.v < B.v^2 := by nlinarith only [mul_lt_mul_of_pos_right B.uv B.vpos]
  have hh := mul_lt_mul_of_pos_left hy (sub_pos.mpr (hv.trans_le hq))
  by_contra! h
  unfold Twin.Pair.val Twin.quad at he
  linarith only [he,hh,mul_le_mul_of_nonneg_left h (mul_pos B.upos B.vpos).le,
    mul_lt_mul_of_pos_left hv B.upos]

end
end SPR.N8.Tail56
