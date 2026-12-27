import SPR.N8.Lower445.Read
import SPR.N8.Shared44.Window

/-!
# The odd window with both late factors retained
-/

namespace SPR.N8.Window445

noncomputable section

open Scale44 Shared44 Projection445


/-- We keep both factors at w in the lower price of the odd width. -/
def θ (G : Geometry) := G.θ * (1 + G.w * G.l)

theorem θpos (G : Geometry) : 0 < θ G := mul_pos
  (mul_pos (sub_pos.mpr ((div_lt_one G.ip).mpr G.wi))
    (add_pos zero_lt_one (mul_pos G.wp G.yp)))
  (add_pos zero_lt_one (mul_pos G.wp G.lp))

variable (B : Lower445.Reading)

theorem cost : θ B.G * (-B.P.H B.P.s) < B.P.D B.P.w := by
  have h := B.P.thirdEq.symm.trans_gt B.P.Ew
  have he := pos_of_mul_pos_right h B.P.Tw.le
  have hh : θ B.G ≤ low B.G (-B.G.w) := by
    have hp := sub_pos.mpr ((div_lt_one B.G.ip).mpr B.G.wi)
    unfold low θ Geometry.θ
    simp only [mul_neg, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [mul_assoc, mul_comm (1 - _ / _), mul_comm B.G.w B.G.y, mul_comm B.G.w B.G.l]
    have hw := B.G.wp
    have hy := B.G.yp
    have hl := B.G.lp
    have hk := B.G.Kp
    gcongr
    · exact B.G.yK.le
    · exact B.G.lN
  rw [B.low_w] at he
  linarith only [he, mul_le_mul_of_nonneg_right hh B.Hneg.le]

theorem window (t : ℝ) (ht : 0 < t) (hd : B.G.d * t < 1) :
    θ B.G * od B.G t < B.Q.Z t := by
  have hp : 0 < B.atT t := add_pos B.sp (mul_pos B.rp ht)
  have hw : B.P.w ≤ B.atT t := B.P.ws.le.trans (le_add_of_nonneg_right (mul_pos B.rp ht).le)
  have hj := mul_lt_mul_of_pos_right (B.G.jh.trans (B.G.hy.trans B.G.yd)) ht
  have ho : 0 < od B.G t := mul_pos (mul_pos (mul_pos
    (add_pos zero_lt_one (div_pos ht B.G.sp)) (sub_pos.mpr hd))
    (sub_pos.mpr (hj.trans hd))) (add_pos zero_lt_one (div_pos ht B.G.cp))
  have hh := (cost B).trans_le (B.data.monoD B.P.wp hw)
  have he := sub_nonneg.mp (B.data.weak _ hp)
  rw [B.axisT, B.axisS] at he
  apply lt_of_mul_lt_mul_left _ B.Spos.le
  refine lt_of_lt_of_le ?_ he
  rw [← B.axis B.data]
  linarith only [mul_lt_mul_of_pos_left hh (mul_pos B.Tpos ho)]

end
end SPR.N8.Window445
