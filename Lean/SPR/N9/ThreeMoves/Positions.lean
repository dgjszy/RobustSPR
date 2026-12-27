import SPR.N9.ThreeMoves.Strip

/-!
# Strict ratios at the only three test positions
-/
namespace SPR.N9.Relocate.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

private theorem right_quot {a b t : ℝ} (h : t < a) (ab : a < b) :
    0 < (t-a)/(t-b) :=
  div_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans ab))

private theorem right_drops {u v a b : ℝ} (uv : u < v) (va : v < a) (ab : a < b) :
    (v-a)/(v-b) < (u-a)/(u-b) := by
  have hn := sub_neg.mpr (va.trans ab)
  have hm := sub_neg.mpr (uv.trans (va.trans ab))
  rw [← neg_div_neg_eq,← neg_div_neg_eq (u-a),
    div_lt_div_iff₀ (neg_pos.mpr hn) (neg_pos.mpr hm)]
  linarith only [mul_pos (sub_pos.mpr uv) (sub_pos.mpr ab)]

theorem ratio_before {t : ℝ} (ht : t < C.i) : 0 < C.multiplierRatio t := by
  have hx := ht.trans (C.iK.trans (C.Kv.trans (C.vd.trans C.dx)))
  exact mul_pos (mul_pos (div_pos_of_neg_of_neg (sub_neg.mpr (ht.trans C.iK)) (sub_neg.mpr ht))
    (right_quot hx C.xk)) (right_quot (hx.trans (C.xk.trans (C.kY.trans C.Yγ))) C.γn)

theorem ratio_at_v : 0 < C.multiplierRatio C.v :=
  mul_pos (mul_pos (div_pos (sub_pos.mpr C.Kv) (sub_pos.mpr (C.iK.trans C.Kv)))
    (right_quot (C.vd.trans C.dx) C.xk)) (right_quot C.vγ C.γn)

theorem ratio_at_y : 0 < C.multiplierRatio C.y := by
  have hγ := C.γn.trans C.ny
  have hk := C.kY.trans (C.Yγ.trans hγ)
  exact mul_pos (mul_pos (div_pos (sub_pos.mpr (C.Kv.trans C.vy))
    (sub_pos.mpr (C.iK.trans (C.Kv.trans C.vy))))
    (div_pos (sub_pos.mpr (C.xk.trans hk)) (sub_pos.mpr hk)))
    (div_pos (sub_pos.mpr hγ) (sub_pos.mpr C.ny))

theorem ratio_uv : C.multiplierRatio C.v < C.multiplierRatio C.u := by
  have hu : 1 < (C.u-C.K)/(C.u-C.i) := by
    rw [lt_div_iff_of_neg (sub_neg.mpr C.ui),one_mul]
    exact sub_lt_sub_left C.iK _
  have hv : (C.v-C.K)/(C.v-C.i) < 1 := by
    rw [div_lt_iff₀ (sub_pos.mpr (C.iK.trans C.Kv)),one_mul]
    exact sub_lt_sub_left C.iK _
  have hx := C.vd.trans C.dx
  exact mul_lt_mul_of_pos_of_nonneg' (mul_lt_mul_of_pos_of_nonneg' (hv.trans hu)
    (right_drops C.uv hx C.xk).le (right_quot hx C.xk) (zero_lt_one.trans hu).le)
    (right_drops C.uv C.vγ C.γn).le (right_quot C.vγ C.γn)
    (mul_pos (zero_lt_one.trans hu) (right_quot (C.uv.trans hx) C.xk)).le

end
end SPR.N9.Relocate.Layout
