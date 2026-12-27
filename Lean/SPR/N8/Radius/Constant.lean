import SPR.N8.Radius.Necessary

/-!
# Cancelling the residual and the two early factors from the constant term
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

open Five

theorem raw (h : Small P.toFrame) (B : Budget P) :
    2 * P.t ^ 2 * (P.t - P.y) ^ 4 <
      5 * P.δ * P.E.coeff 0 * (P.t - P.h) * (P.l - P.t) * P.V 4 := by
  have he := (needed P h B).2.2
  have ht : P.β*P.L.val P.t = P.t^2 := div_mul_cancel₀ _ P.lp.ne'
  have hf : (P.t-P.y)^4 ≤ ((P.t-P.x)*(P.t-P.y))^2 := by
    rw [show (P.t-P.y)^4 = ((P.t-P.y)*(P.t-P.y))^2 by ring]
    have := sub_pos.mpr P.yt
    gcongr
    exact P.xy.le
  have hh : (P.t-P.r)*(P.t-P.s) ≤ (P.t-P.τ)^2 := by
    rw [pow_two]
    have := sub_pos.mpr P.τt
    have := sub_pos.mpr P.st
    gcongr
    · exact P.τr.le
    · exact (P.τc.trans P.cs).le
  have hd := P.dp
  have hs := P.ew.coeff 0
  have hl := sub_pos.mpr P.tl
  have hp := sub_pos.mpr P.ht
  have hv := B.positive
  have hu : 0 ≤ P.δ*P.E.coeff 0*(P.t-P.h)*(P.l-P.t)*P.V 4 := by positivity
  norm_num [Layout.S,Layout.R,Layout.V,Frame.even] at he
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (P.t-P.τ))
  have hr := mul_le_mul_of_nonneg_left hf (mul_nonneg (sq_nonneg P.t) (sq_nonneg (P.t-P.τ)))
  have hx := congrArg (fun z => z*((P.t-P.x)*(P.t-P.y))^2*(P.t-P.τ)^2) ht
  dsimp only at hx
  linarith only [he,hx,hr,mul_le_mul_of_nonneg_right hh hu]

end
end SPR.N8.Radius
