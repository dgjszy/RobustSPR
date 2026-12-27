import SPR.N8.Shared44.Factors

/-!
# An interior point of the entire positive odd-width window
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

namespace Basis

variable (B : Basis)

theorem low_w : B.P.H B.P.w = B.P.H B.P.s * low B.G (-B.G.w) := by
  simpa only [show B.atT (-B.G.w) = B.P.w from by rw [atT,mul_neg,B.w];ring]
    using B.axisH (-B.G.w)

theorem cost : B.G.θ * (-B.P.H B.P.s) < B.P.D B.P.w := by
  have h := B.P.thirdEq.symm.trans_gt B.P.Ew
  have he := pos_of_mul_pos_right h B.P.Tw.le
  have hh : B.G.θ ≤ low B.G (-B.G.w) := by
    have hp := sub_pos.mpr ((div_lt_one B.G.ip).mpr B.G.wi)
    unfold low Geometry.θ
    simp only [mul_neg,neg_div,sub_neg_eq_add,← sub_eq_add_neg]
    rw [mul_comm (1-_/_)]
    apply mul_le_mul_of_nonneg_right _ hp.le
    refine le_trans ?_ (le_mul_of_one_le_right
      (add_pos zero_lt_one (mul_pos B.G.Kp B.G.wp)).le
      (le_add_of_nonneg_right (mul_pos B.G.Np B.G.wp).le))
    rw [mul_comm B.G.w]
    exact add_le_add_right (mul_le_mul_of_nonneg_right B.G.yK.le B.G.wp.le) _
  rw [B.low_w] at he
  linarith only [he,mul_le_mul_of_nonneg_right hh B.Hneg.le]

theorem window (A : B.Source) (t : ℝ) (ht : 0 < t) (hd : B.G.d * t < 1) :
    B.G.θ * od B.G t < B.Q.Z t := by
  have hp : 0 < B.atT t := add_pos B.sp (mul_pos B.rp ht)
  have hw : B.P.w ≤ B.atT t := B.P.ws.le.trans (le_add_of_nonneg_right (mul_pos B.rp ht).le)
  have hj := mul_lt_mul_of_pos_right (B.G.jh.trans (B.G.hy.trans B.G.yd)) ht
  have ho : 0 < od B.G t := mul_pos (mul_pos (mul_pos
    (add_pos zero_lt_one (div_pos ht B.G.sp)) (sub_pos.mpr hd))
    (sub_pos.mpr (hj.trans hd))) (add_pos zero_lt_one (div_pos ht B.G.cp))
  have hh := (B.cost.trans_le (A.monoD B.P.wp hw))
  have he := sub_nonneg.mp (A.weak _ hp)
  rw [B.axisT,B.axisS] at he
  apply lt_of_mul_lt_mul_left _ B.Spos.le
  refine lt_of_lt_of_le ?_ he
  rw [← B.axis A]
  linarith only [mul_lt_mul_of_pos_left hh (mul_pos B.Tpos ho)]

end Basis

end
end SPR.N8.Shared44
