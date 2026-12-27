import SPR.N8.Stack.EarlyCap

/-!
# Three rates from the early quadratic

At the far contact use 2/(w+v). Together with the excess 2/(w−v)
this pays even the derivative bound for a reversed quartic width.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Slice

variable {A : Central.Data} (P : Slice A)

variable (hm : A.b < P.R.m)
include hm

theorem offset : -A.v < P.L.m := by
  rcases le_total 0 P.L.m with hs|hs
  · exact (neg_neg_of_pos (A.up.trans A.uv)).trans_le hs
  have hb := A.bp
  have he := (P.upper_b hm).trans_le
    ((mul_le_of_le_one_right A.lam_pos.le
      (sub_le_self _ (div_pos P.L.pp (mul_pos A.ap A.bp)).le)).trans A.small_lam.le)
  rw [g,div_lt_iff₀ hb] at he
  have hi : A.b-2*P.L.m < A.u-A.a := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [he,P.L.low A.b]
  linarith only [hi,A.uv,A.ap,A.bp,hs]

theorem far_rate {w : ℝ} (hw : A.v < w) (hp : 0 < P.L.val w) :
    2 / (w + A.v) < P.L.rate w := by
  have hv := A.up.trans A.uv
  have hx := A.bu.trans A.uv
  have hy := (P.small hm).trans (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
    (A.ab.trans hx) hx.le A.bp hv.le)
  rw [Pair.rate,div_lt_div_iff₀ (add_pos (hv.trans hw) hv) hp,Pair.val,quad]
  linarith only [hy,mul_pos (sub_pos.mpr hw) (show 0 < A.v+P.L.m by linarith only [P.offset hm])]

theorem rate_pos : 1 / (A.x - A.c) < P.L.rate A.x := by
  have hc := A.ca.trans (A.ab.trans A.bd)
  rw [Pair.rate,div_lt_div_iff₀ (sub_pos.mpr (hc.trans A.dx)) P.px.1]
  have h := (P.bias hm).2
  unfold Pair.val quad at h ⊢
  linarith only [h,mul_pos (sub_pos.mpr A.dx)
    (add_pos (sub_pos.mpr hc) (sub_pos.mpr (hc.trans A.dx)))]

theorem rate_top : P.L.rate A.x ≤ 2 / (A.x - A.u) := by
  have hu := sub_pos.mpr (A.uv.trans A.vx)
  rcases lt_or_ge P.L.m 0 with he|he
  · have h₁ := one_div_le_one_div_of_le hu (sub_le_self A.x A.up.le)
    have h₂ := one_div_le_one_div_of_le hu (sub_le_sub_left (he.trans A.up).le A.x)
    rw [show 2/(A.x-A.u) = 1/(A.x-A.u)+1/(A.x-A.u) by ring]
    linarith only [P.L.left he A.xp,h₁,h₂]
  · have hb := P.low_center hm
    exact (P.L.before he (hb.trans A.bx)).trans
      (div_le_div_of_nonneg_left two_pos.le hu (sub_le_sub_left (hb.trans A.bu).le _))

end Slice

end
end SPR.N8.Stack
