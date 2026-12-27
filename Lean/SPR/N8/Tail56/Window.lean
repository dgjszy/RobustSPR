import SPR.N8.Tail56.OneFactor
import SPR.N8.Tail56.Distance
import SPR.N8.Tail56.Late

/-!
# The two relative distances controlling the slow branch
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

include R

theorem early (hs : B.L.m * B.v ≤ B.L.p) (hm : 0 < B.H.eval B.m) :
    (B.m - B.y) * R.Y < 5 * B.y * (B.m - B.v) := by
  have ht := mul_pos (sub_pos.mpr B.τu) (sub_pos.mpr B.τv)
  have he : (I.β-B.τ)/((B.u-B.τ)*(B.v-B.τ)) < 5/R.Y := by
    rw [div_lt_div_iff₀ ht R.yPos,mul_comm _ R.Y]
    exact isolate R hs
  have hh := (across I hm).trans (mul_lt_mul_of_pos_left he
    (sub_pos.mpr (B.τx.trans B.xy)))
  rw [← mul_div_assoc,div_lt_div_iff₀ (sub_pos.mpr B.vm) R.yPos] at hh
  linarith only [hh,mul_pos B.τp (sub_pos.mpr B.vm)]

theorem distance (hs : B.L.m * B.v ≤ B.L.p) (hm : 0 < B.H.eval B.m) :
    (B.m - B.y) * B.l < 5 * B.y * B.m := by
  have hh := (mul_lt_mul_of_pos_left (length R) (sub_pos.mpr B.ym)).trans (early R hs hm)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr B.vl).le
  linarith only [mul_lt_mul_of_pos_right hh B.lpos,
    mul_pos (mul_pos B.ypos B.vpos) (sub_pos.mpr B.ml)]

theorem secondDistance (hs : B.L.m * B.v ≤ B.L.p) (hm : 0 < B.H.eval B.m) (hj : B.m < B.j) :
    (B.m - I.Ω) * B.l < 5 * I.Ω ^ 2 := by
  have hh := mul_lt_mul_of_pos_left (length' R hj) (sub_pos.mpr B.ym)
  have hg := mul_lt_mul_of_pos_right (early R hs hm) (sub_pos.mpr I.vo)
  have hx : (B.m-B.y)*(B.l-B.v) < 5*B.y*(I.Ω-B.v) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.vm).le
    linarith only [hh,hg]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr B.vl).le
  linarith only [mul_lt_mul_of_pos_right hx B.lpos,
    mul_pos (mul_pos (sub_pos.mpr I.yo) (sub_pos.mpr B.vl)) B.lpos,
    mul_pos (mul_pos (sub_pos.mpr I.yo) (sub_pos.mpr I.vo)) B.lpos,
    mul_pos (mul_pos I.po B.vpos) (sub_pos.mpr I.ol)]

end
end SPR.N8.Tail56
