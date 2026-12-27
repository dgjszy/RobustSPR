import SPR.N9.SecantPins.Cancel

/-!
# No quotient singularity anywhere in the closed interval
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Fourth Filter Set
open Terminal.Frame
variable (C : Layout)

theorem πu : C.π < C.u := C.πb.trans (C.bs.trans C.su)
theorem ξu : C.ξ < C.u := C.ξπ.trans (πu C)
theorem au : C.a < C.u := C.aξ.trans (ξu C)
theorem αu : C.α < C.u := C.αρ.trans (C.ρη.trans C.ηu)
theorem cu : C.c < C.u := C.ca.trans (au C)
theorem vY : C.v < C.Y := C.vd.trans (C.dx.trans (C.xk.trans C.kY))
theorem vj : C.v < C.j := C.vy.trans C.yj
theorem vO : C.v < C.O := C.vy.trans C.yO
theorem πpos : 0 < C.π := C.zero_η.trans (C.ηξ.trans C.ξπ)
theorem uK : C.u < C.K := C.ui.trans C.iK
theorem iv : C.i < C.v := C.iK.trans C.Kv

variable {C} {t : ℝ}

theorem affine_pos (ht : t ≤ C.v) : 0 < affine C t := by
  unfold affine
  linarith only [mul_pos (sub_pos.mpr C.ui) (sub_pos.mpr C.Kv),
    mul_nonneg (sub_nonneg.mpr ht) (sub_pos.mpr C.iK).le]

theorem Wpos (ht : t ∈ Icc C.u C.v) : 0 < (E C).eval t :=
  (source C).good.pos _ (C.zero_u.trans_le ht.1)

theorem lhs_pos (ht : t ∈ Icc C.u C.v) : 0 < lhs C t := by
  have hc := (cu C).trans_le ht.1
  have hd := ht.2.trans_lt C.vd
  have hj := ht.2.trans_lt (vj C)
  have hv : 0 < C.Vw.eval t := by
    rw [C.low]
    exact mul_pos C.lop (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (sub_pos.mpr hc) (sub_neg.mpr hd)) (sub_neg.mpr hj))
  have hp := C.zero_u.trans_le ht.1
  exact mul_pos (mul_pos hv (Wpos ht)) (mul_pos (C.lead_pos _ _)
    (mul_pos (mul_pos hp (sub_pos.mpr ((ξu C).trans_le ht.1)))
      (sub_pos.mpr (ht.2.trans_lt (vN C)))))

theorem rhs_pos (ht : t ∈ Icc C.u C.v) : 0 < rhs C t := by
  have ha := (au C).trans_le ht.1
  have hb := (C.bs.trans C.su).trans_le ht.1
  have hp := ht.2.trans_lt (vp C)
  have hq := ht.2.trans_lt (vq C)
  have h : 0 < big C t := by
    change 0 < (source C).big.eval t
    rw [(source C).square]
    apply mul_pos ((source C).top true)
    exact sq_pos_of_ne_zero (mul_pos (mul_pos (mul_pos_of_neg_of_neg
      (sub_neg.mpr ha) (sub_neg.mpr hb)) (sub_pos.mpr hp)) (sub_pos.mpr hq)).ne'
  apply mul_pos h
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (C.lead_pos _ _)
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ((αu C).trans_le ht.1))
      (sub_pos.mpr (ht.2.trans_lt (vY C)))) (sub_pos.mpr (ht.2.trans_lt (vO C)))))
      neg_one_lt_zero

end
end SPR.N9.SecantPins
