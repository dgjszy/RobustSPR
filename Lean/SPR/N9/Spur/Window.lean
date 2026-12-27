import SPR.N9.Spur.Single
import SPR.N9.Spur.Across

/-!
# Two physical distances and their sharpened estimate for a large intercept
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

include R

theorem early (hs : B.L.m * B.v ≤ B.L.p) (hm : 0 < B.H.eval B.m) :
    (B.m - B.y) * R.Y < 5 * B.y * (B.m - B.v) := by
  have ht := mul_pos (sub_pos.mpr B.τu) (sub_pos.mpr B.τv)
  have he : (I.β - B.τ) / ((B.u - B.τ) * (B.v - B.τ)) < 5 / R.Y := by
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
  have hx : (B.m - B.y) * (B.l - B.v) < 5 * B.y * (I.Ω - B.v) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.vm).le
    linarith only [hh,hg]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr B.vl).le
  linarith only [mul_lt_mul_of_pos_right hx B.lpos,
    mul_pos (mul_pos (sub_pos.mpr I.yo) (sub_pos.mpr B.vl)) B.lpos,
    mul_pos (mul_pos (sub_pos.mpr I.yo) (sub_pos.mpr I.vo)) B.lpos,
    mul_pos (mul_pos I.po B.vpos) (sub_pos.mpr I.ol)]

theorem middleOnly (hs : B.L.m * B.v ≤ B.L.p) (hq : B.v ^ 2 ≤ B.L.p) :
    1 < ell (B := B) ∧ mid (B := B) I.β < (R.Y + (B.v - B.u)) / R.Y ∧
    (B.L.p - B.u * B.v) * R.Y < B.u * B.L.val B.v := by
  have hp : B.u * B.v < B.L.p := by nlinarith only [hq,mul_lt_mul_of_pos_right B.uv B.vpos]
  have he : 1 < ell (B := B) := by
    rw [ell,one_lt_div (mul_pos R.Lpos B.upos)]
    unfold Twin.Pair.val Twin.quad
    linarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr B.uv)]
  have h : ell (B := B) * mid (B := B) I.β < (R.Y + (B.v - B.u)) / R.Y := by
    have hh := (div_pos B.upos B.vpos).trans_le (regular R hs)
    have ha := mul_pos hh (zero_lt_one.trans (middle I.tb I.bu))
    have hb := lt_mul_of_one_lt_right ha R.frontOne
    exact (hb.trans (lt_mul_of_one_lt_right (ha.trans hb) (middle R.tg R.gu))).trans_le R.ratio
  have hm := middle I.tb I.bu
  refine ⟨he,(lt_mul_of_one_lt_left (zero_lt_one.trans hm) he).trans h,?_⟩
  have hh := (lt_mul_of_one_lt_right (zero_lt_one.trans he) hm).trans h
  rw [ell,div_lt_div_iff₀ (mul_pos R.Lpos B.upos) R.yPos] at hh
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
  unfold Twin.Pair.val Twin.quad at hh ⊢
  linarith only [hh]

theorem near (hs : B.L.m * B.v ≤ B.L.p) (hm : 0 < B.H.eval B.m)
    (hq : B.v ^ 2 ≤ B.L.p) : (B.m - B.y) * B.l < B.y * B.m := by
  have ht := (middleOnly R hs hq).2.1
  rw [mid,div_lt_div_iff₀ (mul_pos (sub_pos.mpr B.τv) (sub_pos.mpr I.bu)) R.yPos] at ht
  have hy := sub_pos.mpr (B.τx.trans B.xy)
  have hh : (I.β - B.τ) / ((B.u - B.τ) * (B.v - B.τ)) < 1 / (B.l - B.τ) := by
    rw [div_lt_div_iff₀ (mul_pos (sub_pos.mpr B.τu) (sub_pos.mpr B.τv))
      (sub_pos.mpr (B.τv.trans B.vl))]
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
    linarith only [ht,mul_lt_mul_of_pos_right (length R)
      (mul_pos (sub_pos.mpr B.uv) (sub_pos.mpr I.tb))]
  have he := (across I hm).trans (mul_lt_mul_of_pos_left hh hy)
  rw [← mul_div_assoc,div_lt_div_iff₀ (sub_pos.mpr B.vm)
    (sub_pos.mpr (B.τv.trans B.vl))] at he
  linarith only [he,mul_pos B.τp (sub_pos.mpr B.vy),mul_pos B.ypos B.vpos]


end Coordinates
end
end SPR.N9.Spur

