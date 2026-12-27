import SPR.N8.Tail66.Origin
import SPR.N8.Tail66.Width

/-!
# The far width case for a large residual constant
-/

namespace SPR.N8.Tail66

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle Tail56

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem separation (I : Interp B) (hz : 2 * I.ζ < 1) :
    2 * B.y < I.Ω - B.v ∧ B.u ≤ B.y - B.v := by
  have hu := B.upos
  have hv := B.vpos
  have hy := B.ypos
  have ha := sub_pos.mpr B.vy
  have he : 2*B.y < I.Ω-B.v := by
    linarith only [I.large,mul_lt_mul_of_pos_right hz (add_pos I.po hv)]
  have hh : 2*(B.y-B.v)^2 > B.v^2+B.u*B.v+B.u^2 := by
    linarith only [proportion I,mul_lt_mul_of_pos_right hz
      (show 0 < B.v^2+B.u*B.v+B.u^2 by positivity),mul_pos ha (sub_pos.mpr B.xy)]
  have hh' : B.u ≤ B.y-B.v := by
    by_contra! hn
    nlinarith only [hh,mul_lt_mul_of_pos_left B.uv hu,
      mul_lt_mul_of_pos_right B.uv hv,mul_pos ha (sub_pos.mpr hn),
      mul_pos hu (sub_pos.mpr hn)]
  exact ⟨he,hh'⟩

include R

theorem beyond (h : B.y ^ 2 ≤ B.L.p) (hz : 2 * I.ζ < 1) : B.L.m < -B.y := by
  have hu := B.upos
  have hv := B.vpos
  have hy := B.ypos
  have ha := sub_pos.mpr B.vy
  obtain ⟨he,hh'⟩ := separation I hz
  by_contra! hm
  have hp : 0 < B.L.p-B.u*B.v := by
    nlinarith only [h,mul_lt_mul_of_pos_right B.uv hv,mul_pos ha (add_pos hy hv)]
  have ho := (he.trans_le R.yLe)
  have hs := (readings R h).1
  unfold Twin.Pair.val Twin.quad at hs
  have hg : B.y < 2*B.y := by linarith
  linarith only [hs,mul_lt_mul_of_pos_left ho hp,mul_le_mul_of_nonneg_left hm (mul_pos hu hv).le,
    mul_le_mul_of_nonneg_left h (sub_pos.mpr ((B.uv.trans B.vy).trans hg)).le,
    mul_le_mul_of_nonneg_right hh' (sq_nonneg (B.v+B.y)),
    mul_pos ha (mul_pos ha (add_pos hy hv)),mul_pos (mul_pos hy hv) (sub_pos.mpr B.uv)]

end
end SPR.N8.Tail66
