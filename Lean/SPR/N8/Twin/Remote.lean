import SPR.N8.Twin.Near

/-!
# The remote terms of the second tangent equation
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Neighbour

variable {S Q : ℝ[X]} {P : Data S Q} (F : Neighbour P)

def remote (t : ℝ) :=
  gap P.y t - gap P.h t + (gap P.y t - gap P.l t) - F.M.rate t

theorem remote_pos {t : ℝ} (hy : t < P.y) (hp : 0 < t) : 0 < F.remote t := by
  have hm := hy.trans F.later
  have ha := (sq_pos_of_ne_zero (sub_ne_zero.mpr hm.ne)).trans_le
    (F.M.lower (hp.trans hm).le t)
  have hn : F.M.rate t < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg two_pos (sub_neg.mpr hm)) ha
  have h₁ := sub_pos.mpr (gap_lt hy P.yh)
  have h₂ := sub_pos.mpr (gap_lt hy (P.yh.trans P.hl))
  unfold remote
  linarith only [h₁,h₂,hn]

theorem remote_change :
    F.remote P.v - F.remote P.u ≤ (P.v - P.u)*
      (gap P.x P.u * F.remote P.v + gap P.x P.v * F.remote P.u) := by
  have hv := P.vx.trans (P.xy.trans F.later)
  have hu := P.uv.trans hv
  have h₁ := (sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne)).trans_le
    (F.M.lower (P.vp.trans hv).le P.u)
  have h₂ := (sq_pos_of_ne_zero (sub_ne_zero.mpr hv.ne)).trans_le
    (F.M.lower (P.vp.trans hv).le P.v)
  have hn : F.M.rate P.u < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (sub_neg.mpr hu)) h₁
  have hm : F.M.rate P.v < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (sub_neg.mpr hv)) h₂
  have ht := F.M.remote P.uv hv P.vp
  have hg : 1/(F.M.m-P.v) < gap P.x P.v := gap_lt P.vx (P.xy.trans F.later)
  have ha := mul_lt_mul_of_pos_left hg (mul_pos (sub_pos.mpr P.uv) (neg_pos.mpr hn))
  have hb := mul_pos (sub_pos.mpr P.uv) (mul_pos (gap_pos (P.uv.trans P.vx)) (neg_pos.mpr hm))
  unfold remote
  linarith only [ht,ha,hb,Middle.difference P.uv P.vx P.xy P.yh,
    Middle.difference P.uv P.vx P.xy (P.yh.trans P.hl)]

end Neighbour

end
end SPR.N8.Twin
