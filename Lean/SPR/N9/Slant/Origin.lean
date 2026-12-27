import SPR.N9.Slant.Axis

/-!
# The projected pole in both directions
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Axis

variable {B : Data} (F : Axis B)

open Coordinates

theorem cap (hj : 2 * B.y ≤ B.j) : F.k ≤ F.t * F.x / (2 * F.t + F.x) := by
  have h₁ := F.tp
  have h₂ := F.xp
  rw [le_div_iff₀ (by positivity)]
  have h₃ := sub_pos.mpr B.vy
  have h₄ := sub_pos.mpr B.vj
  have h₅ := B.vpos
  have h₆ := F.pos
  unfold t x k
  field_simp
  linarith only [hj]

theorem wt (hj : 2 * B.y ≤ B.j) : F.w < F.t :=
  F.wk.trans (div_lt_div_of_pos_left F.pos B.vpos (by linarith only [hj,B.vy]))

include F in
theorem intercept : (B.L.p - B.u * B.v) * (B.l - B.v) < B.u * B.L.val B.v := by
  by_cases h : B.L.p ≤ B.u * B.v
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_pos.mpr B.vl).le).trans_lt (mul_pos B.upos F.lp)
  have hp := sub_pos.mpr (lt_of_not_ge h)
  have he : 1 < ell (B := B) := by
    rw [ell,one_lt_div (mul_pos F.lp B.upos)]
    unfold Twin.Pair.val Twin.quad
    linarith only [mul_pos hp (sub_pos.mpr B.uv)]
  have hh := lt_mul_of_one_lt_right (zero_lt_one.trans he) (middle F.I.tb F.I.bu)
  have ha := lt_mul_of_one_lt_right (zero_lt_one.trans (he.trans hh)) F.R.frontOne
  have hb := lt_mul_of_one_lt_right (zero_lt_one.trans ((he.trans hh).trans ha))
    (middle F.R.tg F.R.gu)
  have hi := ((hh.trans ha).trans hb).trans_le F.R.ratio
  rw [ell,div_lt_div_iff₀ (mul_pos F.lp B.upos) F.R.yPos] at hi
  refine (mul_lt_mul_of_pos_left (length F.R) hp).trans ?_
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.uv).le
  unfold Twin.Pair.val Twin.quad at hi ⊢
  linarith only [hi]

theorem lower : F.t - F.w + F.h * (F.r + F.t * F.w) < F.s := by
  have h₁ := F.pos
  have h₂ := F.lp
  have h₃ := B.vpos
  have h₄ := sub_pos.mpr B.vl
  unfold t w h r s
  field_simp
  have h₅ := F.intercept
  unfold Twin.Pair.val Twin.quad at h₅ ⊢
  linarith only [h₅]

theorem disc (hq : B.L.m ^ 2 ≤ B.L.p) : F.s ^ 2 / 4 ≤ F.r := by
  have h₁ := F.pos
  have h₂ := F.lp
  unfold s r
  field_simp
  unfold Twin.Pair.val Twin.quad
  linarith only [hq]

end Axis

end
end SPR.N9.Slant

