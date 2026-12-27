import SPR.N9.Spaced.Near
import SPR.N9.Spur.Reserve

/-!
# Spending only the true minimum intercept in the two-factor estimate
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)


include R

theorem paid (h : B.y ^ 2 ≤ B.L.p) (hz : 1 ≤ 2 * I.ζ) :
    B.v * (2 * (B.y - B.v) + (B.v - B.u)) < I.gain B.v * (B.L.p - B.u * B.v) := by
  have hs := short R h hz
  have hp : 0 < B.L.p - B.u * B.v := by
    nlinarith only [h,mul_lt_mul_of_pos_right B.uv B.vpos,
      mul_pos (sub_pos.mpr B.vy) (add_pos B.ypos B.vpos)]
  have hl : B.y ^ 2 - B.u * B.v ≤ B.v ^ 2 + B.u * B.v + B.u ^ 2 := by
    have hu : B.y < B.v + B.u := by linarith only [hs,B.uv,B.vpos]
    linarith only [pow_le_pow_left₀ B.ypos.le hu.le 2,
      mul_pos (sub_pos.mpr B.uv) B.vpos]
  have hd := proportion I (by linarith only [hs,B.vpos])
  linarith only [mul_lt_mul_of_pos_right I.baseline hp,
    mul_le_mul_of_nonneg_left h I.zp.le,hd,
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr I.z1),
    mul_pos (sub_pos.mpr B.vy) (sub_pos.mpr B.xy)]

theorem jointBound (hq : B.y ^ 2 ≤ B.L.p) :
    ell (B := B) + mid (B := B) I.β < 1 + (R.Y + (B.v - B.u)) / R.Y := by
  have hy := (pow_le_pow_left₀ B.vpos.le B.vy.le 2).trans hq
  have hl := (R.middleOnly (high B.vpos hy rfl) hy).1
  have hm := middle I.tb I.bu
  have hp := one_lt_mul_of_lt_of_le hl hm.le
  have ht := one_lt_mul_of_lt_of_le hp R.frontOne.le
  have hs := lt_mul_of_one_lt_right (zero_lt_one.trans ht) (middle R.tg R.gu)
  have hf := lt_mul_of_one_lt_right (zero_lt_one.trans hp) R.frontOne
  linarith only [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hm),hs,hf,R.ratio]

theorem estimate (hq : B.y ^ 2 ≤ B.L.p) : R.Y * E B + R.Y * G I < 1 := by
  have h := jointBound R hq
  rw [R.ell_eq,mid_eq] at h
  have hp := R.yPos
  field_simp at h
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
  linarith only [h]

theorem paidPart (hq : B.y ^ 2 ≤ B.L.p) (hz : 1 ≤ 2 * I.ζ) :
    2 * (B.y - B.v) + (B.v - B.u) < B.u * (R.Y * E B) := by
  have hh := paid R hq hz
  have ha := sub_pos.mpr B.uv
  have hb := sub_pos.mpr B.vy
  have hw := mul_lt_mul_of_pos_left R.small (add_pos (mul_pos zero_lt_two hb) ha)
  have hu := B.upos
  have hv := R.Lpos
  unfold E
  field_simp
  apply lt_of_mul_lt_mul_left _ (I.gain_pos B.vpos).le
  linarith only [mul_lt_mul_of_pos_right hh R.yPos,hw]

theorem remaining (hq : B.y ^ 2 ≤ B.L.p) (hz : 1 ≤ 2 * I.ζ) :
    B.u * (R.Y * G I) < B.v - 2 * ((B.y - B.v) + (B.v - B.u)) := by
  linarith only [paidPart R hq hz,mul_lt_mul_of_pos_left (estimate R hq) B.upos]


end
end SPR.N9.Spaced

