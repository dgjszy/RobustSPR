import SPR.N9.Spaced.Readings
import SPR.N9.Spaced.Proportion

/-!
# A large intercept and a large leading ratio give a short interval
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)


include R

theorem intake (h : B.y ^ 2 ≤ B.L.p) :
    I.ζ * (B.y ^ 2 - B.u * B.v) < B.u * B.v := by
  have hh := (readings R h).1
  apply lt_of_mul_lt_mul_right _ R.yPos.le
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos I.zp R.yPos).le,
    mul_lt_mul_of_pos_left R.small B.upos,mul_lt_mul_of_pos_left hh I.zp,
    mul_lt_mul_of_pos_right I.baseline (mul_pos B.upos R.Lpos)]

theorem short (h : B.y ^ 2 ≤ B.L.p) (hz : 1 ≤ 2 * I.ζ) :
    2 * ((B.y - B.v) + (B.v - B.u)) < B.v := by
  have he := intake R h
  have hu := B.upos
  have hv := B.vpos
  have ha := sub_pos.mpr B.vy
  have hb := sub_pos.mpr B.xy
  have hf : 0 < B.y ^ 2 - B.u * B.v := by
    nlinarith only [mul_lt_mul_of_pos_right B.uv hv,mul_pos ha (add_pos B.ypos hv)]
  have hk : B.y ^ 2 < 3 * B.u * B.v := by
    linarith only [he,mul_le_mul_of_nonneg_right hz hf.le]
  have hs : B.y - B.v < B.u := by
    by_contra! hn
    nlinarith only [hk,sq_nonneg (B.v - B.u),mul_pos hu hv,
      mul_nonneg (sub_nonneg.mpr hn) (add_pos B.ypos (add_pos hu hv)).le]
  have hd := proportion I hs
  have hl : B.y ^ 2 - B.u * B.v < B.v ^ 2 + B.u * B.v + B.u ^ 2 := by
    nlinarith only [hk,mul_lt_mul_of_pos_right B.uv hv,sq_pos_of_pos hu]
  apply lt_of_mul_lt_mul_left _ hv.le
  linarith only [he,hd,mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr I.z1),mul_pos ha hb]

end
end SPR.N9.Spaced

