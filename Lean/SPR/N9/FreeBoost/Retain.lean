import SPR.N9.FreeBoost.Even

/-!
# Keep the last weak root in both normalized lower bounds
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def vFactor := C.payFactor * C.lastRatio C.v
def kFactor := C.payFactor * C.lastRatio C.k

theorem lastRatio_anti : StrictAnti C.lastRatio := by
  intro x y h
  exact div_lt_div_of_pos_right (sub_lt_sub_left h C.l) (sub_pos.mpr C.ql)

theorem vFactor_pos : 0 < C.vFactor := mul_pos C.payFactor_pos (one_pos.trans (C.lastRatio_gt C.vq))
theorem kFactor_pos : 0 < C.kFactor := mul_pos C.payFactor_pos (one_pos.trans (C.lastRatio_gt C.kq))
theorem kFactor_lt : C.kFactor < C.vFactor :=
  mul_lt_mul_of_pos_left (C.lastRatio_anti C.vk) C.payFactor_pos

theorem fifth_with_factor :
    C.vFactor * (C.vPrice * C.normPt C.k) < C.measureZ C.v := by
  have hn := sub_pos.mpr C.vN
  have hh := sub_pos.mpr C.vh
  have h := mul_lt_mul_of_pos_left (C.even_factor le_rfl C.vk)
    (mul_pos (mul_pos C.vPrice_pos hh) (one_pos.trans (C.lastRatio_gt C.vq)))
  have hp : C.vFactor * (C.vPrice * (C.h - C.v) * (C.k - C.v)) < C.endZ C.v := by
    apply lt_of_mul_lt_mul_right _ hn.le
    rw [C.fifth_end]
    unfold vFactor
    linarith only [h]
  rw [C.measure_eq]
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hp C.scaleZ_pos)
  have := C.lateUnit_pos
  unfold scaleZ normPt backPt
  field_simp

theorem sixth_with_factor : C.kFactor * C.xFloor < -C.endZ C.x := by
  have hk := sub_pos.mpr C.xk
  have hn := sub_pos.mpr C.xn
  have hh := sub_pos.mpr C.xh
  have hp := C.even_factor C.vx.le C.xk
  have ht := mul_pos (mul_pos C.payFactor_pos hk) (sub_pos.mpr C.xN)
  have hv := mul_lt_mul C.xAmount_lt hp.le ht (C.xAmount_pos.trans C.xAmount_lt).le
  have ha := mul_pos (mul_pos C.xAmount_pos ht) hh
  have hb := mul_lt_mul_of_pos_right hv hh
  have he := mul_lt_mul hb (C.lastRatio_anti C.xk).le (one_pos.trans (C.lastRatio_gt C.kq))
    (ha.trans hb).le
  apply lt_of_mul_lt_mul_right _ (mul_pos hk hn).le
  rw [← mul_assoc (-C.endZ C.x) (C.k - C.x),C.sixth_value]
  have hi : C.kFactor * C.xFloor * ((C.k - C.x) * (C.n - C.x)) =
      C.xAmount * (C.payFactor * (C.k - C.x) * (C.N - C.x)) * (C.h - C.x) * C.lastRatio C.k := by
    unfold kFactor xFloor
    field_simp
  rw [hi]
  linarith only [he]

theorem xDue_with_factor :
    C.kFactor * (C.normPt C.x * C.xDue) < -C.measureZ C.x / (1 - C.chord.S * C.normPt C.x) := by
  have hm := mul_lt_mul_of_pos_left C.xDue_paid C.kFactor_pos
  have hr := mul_lt_mul_of_pos_left C.sixth_with_factor C.scaleZ_pos
  rw [lt_div_iff₀ (sub_pos.mpr (C.earlier_bound C.xp')),C.measure_eq]
  linarith only [hm,hr]


end SPR.N9.FreePin.Layout
end
