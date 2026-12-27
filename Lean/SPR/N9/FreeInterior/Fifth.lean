import SPR.N9.FreeInterior.Roots
import SPR.N9.FreeChord.Budget

/-!
# A first contribution independent of the middle contact
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem vN : C.v < C.N := C.vn.trans C.nN
theorem vY : C.v < C.Y := C.vk.trans C.kY

theorem fifth_raw :
    C.rawZ C.v * (C.N - C.v) = C.fifthShape * C.firstRatio C.v*
      (C.h - C.v) * (C.Y - C.v) * (C.l - C.v) * C.evenTail C.v := by
  have hh := C.at_fourH
  rw [C.corner,eval_add,eval_mul,eval_mul,C.toFrame.low,C.Hplus,
    C.toFrame.high,C.partF] at hh
  have := C.hp
  have := C.lead_pos true true
  have := sub_pos.mpr C.cv
  have := sub_pos.mpr C.ξv
  have := sub_pos.mpr C.Kv
  have := C.vpos
  unfold rawZ highRate fifthShape rawShape firstRatio evenTail evenScale
  field_simp
  linear_combination -hh

theorem fifth_end :
    C.endZ C.v * (C.N - C.v) = C.vPrice * (C.h - C.v) * (C.Y - C.v) * C.lastRatio C.v * C.evenTail C.v := by
  have := C.φ_pos C.vq.le
  have := sub_pos.mpr C.ql
  unfold endZ vPrice basePrice lastRatio
  field_simp
  linarith only [C.fifth_raw]

theorem fifth_real :
    C.vPrice * (C.h - C.v) * (C.k - C.v) < C.endZ C.v := by
  have ht := (lt_add_of_pos_right _ C.evenRoom_pos).trans (C.even_charge C.vpos.le)
  have hp := mul_pos C.vPrice_pos (sub_pos.mpr C.vh)
  have hm := mul_lt_mul_of_pos_left (sub_lt_sub_right C.kY C.v) hp
  have hk := mul_pos hp (sub_pos.mpr C.vY)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr C.vN).le
  rw [C.fifth_end]
  exact mul_lt_mul (hm.trans (lt_mul_of_one_lt_right hk (C.lastRatio_gt C.vq)))
    ht.le (sub_pos.mpr C.vN) (mul_pos hk (one_pos.trans (C.lastRatio_gt C.vq))).le

theorem fifth_bill :
    C.vPrice * C.normPt C.k < C.measureZ C.v := by
  have ht := mul_lt_mul_of_pos_left C.fifth_real C.scaleZ_pos
  rw [C.measure_eq]
  apply lt_of_eq_of_lt _ ht
  have := C.lateUnit_pos
  have := sub_pos.mpr C.vh
  unfold normPt scaleZ backPt
  field_simp


end SPR.N9.FreePin.Layout
end
