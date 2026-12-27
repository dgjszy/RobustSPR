import SPR.N8.Radius.Budget

/-!
# Harmonic radius and the two readings of the residual quadratic
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

def Small (F : Frame) := F.L.p * (F.h + F.j) ≤ 2 * F.L.m * F.h * F.j

variable {P} (h : Small P.toFrame)

include h

theorem centerPos : 0 < P.L.m := by
  have ht := mul_pos P.L.pp (add_pos P.hpos P.pj)
  unfold Small at h
  by_contra! hn
  exact (ht.trans_le h).not_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hn]) P.hpos.le) P.pj.le)

theorem above : P.L.p < P.L.m * P.j := by
  apply lt_of_mul_lt_mul_right _ (add_pos P.hpos P.pj).le
  unfold Small at h
  linarith only [h,mul_pos (mul_pos (centerPos h) P.pj) (sub_pos.mpr P.hj)]

theorem below : P.L.p < 2 * P.L.m * P.h := by
  apply lt_of_mul_lt_mul_right _ (add_pos P.hpos P.pj).le
  have hh := mul_pos (mul_pos (centerPos h) P.hpos) P.hpos
  unfold Small at h
  linarith only [h,hh]

theorem alpha : 1 ≤ P.α := by
  rw [α,le_div_iff₀ P.lp,Twin.Pair.val,Twin.quad]
  linarith only [above h,mul_pos (centerPos h) (sub_pos.mpr P.jt)]

theorem beta : 1 ≤ P.β := by
  rw [β,le_div_iff₀ P.lp,Twin.Pair.val,Twin.quad]
  linarith only [below h,mul_pos (centerPos h) (sub_pos.mpr P.ht)]

theorem ratio {s : ℝ} (hs : P.h < s) (ht : s < P.t) :
    P.L.val s * P.t ^ 2 ≤ s ^ 2 * P.L.val P.t := by
  have hh := mul_pos (centerPos h) (mul_pos (sub_pos.mpr hs) P.pos)
  have he : P.L.p*(P.t+s) < 2*P.L.m*s*P.t := by
    apply lt_of_mul_lt_mul_right _ (add_pos P.hpos P.pj).le
    have hp := mul_pos (mul_pos (centerPos h) P.hpos)
      (mul_pos (sub_pos.mpr P.jt) (P.hpos.trans hs))
    have hx := mul_pos hh P.pj
    unfold Small at h
    linarith only [mul_le_mul_of_nonneg_right h (add_pos P.pos (P.hpos.trans hs)).le,hp,hx]
  unfold Twin.Pair.val Twin.quad
  linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr he)]

end
end SPR.N8.Radius
