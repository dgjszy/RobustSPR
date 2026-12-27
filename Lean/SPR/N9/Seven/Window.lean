import SPR.N9.Seven.Transfer

/-!
# A common nondecreasing odd width from the third early contact into the open window
-/

namespace SPR.N9.Seven

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Bridge112

namespace Stage

variable (B : Stage)

open Shared44

theorem low_w : B.H B.P.w =
    B.H B.P.s * (low B.G (-B.G.w) * (1 - B.Q.o * (-B.G.w))) := by
  simpa only [show B.atT (-B.G.w) = B.P.w from by rw [atT,mul_neg,B.w];ring]
    using B.axisH (-B.G.w)

theorem cost (A : B.Source) : B.G.θ * (-B.H B.P.s) < A.D B.P.w := by
  have h := A.thirdEq.symm.trans_gt B.P.Ew
  have he := pos_of_mul_pos_right h B.Tw.le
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
  have h₀ : 0 < B.G.θ := Shape.theta B.G
  have h₁ : 1 ≤ 1 - B.Q.o * (-B.G.w) := by
    rw [mul_neg,sub_neg_eq_add]
    exact le_add_of_nonneg_right (mul_pos B.Q.op B.G.wp).le
  have hz := hh.trans (le_mul_of_one_le_right (h₀.le.trans hh) h₁)
  linarith only [he,mul_le_mul_of_nonneg_right hz B.Hneg.le]

theorem window (A : B.Source) (t : ℝ) (ht : 0 < t) (hd : B.G.d * t < 1) :
    B.G.θ * od B.G t * (1 - B.Q.ζ * t) < B.Q.Z t := by
  have hp : 0 < B.atT t := add_pos B.sp (mul_pos B.rp ht)
  have hw : B.P.w ≤ B.atT t := B.P.ws.le.trans (le_add_of_nonneg_right (mul_pos B.rp ht).le)
  have hj := mul_lt_mul_of_pos_right (B.G.jh.trans (B.G.hy.trans B.G.yd)) ht
  have ho : 0 < od B.G t := mul_pos (mul_pos (mul_pos
    (add_pos zero_lt_one (div_pos ht B.G.sp)) (sub_pos.mpr hd))
    (sub_pos.mpr (hj.trans hd))) (add_pos zero_lt_one (div_pos ht B.G.cp))
  have hz := sub_pos.mpr ((mul_lt_mul_of_pos_right B.Q.zj ht).trans (hj.trans hd))
  have hh := ((B.cost A).trans_le (A.monoD B.P.wp hw))
  have he := sub_nonneg.mp (A.weak _ hp)
  rw [B.axisT,B.axisS] at he
  apply lt_of_mul_lt_mul_left _ B.Spos.le
  refine lt_of_lt_of_le ?_ he
  rw [← B.axis A]
  linarith only [mul_lt_mul_of_pos_left hh (mul_pos B.Tpos (mul_pos ho hz))]


end Stage

end
end SPR.N9.Seven

