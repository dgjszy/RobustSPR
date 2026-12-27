import SPR.N9.FreeInterior.Credit

/-!
# Comparing each of the three positive factors in the sixth payment
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem xh : C.x < C.h := C.xk.trans C.kh
theorem xn : C.x < C.n := C.xk.trans C.kn
theorem xN : C.x < C.N := C.xn.trans C.nN
theorem xq : C.x < C.q := C.xp'.trans C.pq

def xAmount := C.basePrice * C.fifthScale * C.Φ C.x * (C.x - C.i)
def xFloor := C.xAmount * ((C.h - C.x) / (C.n - C.x)) * (C.N - C.x)

theorem xAmount_pos : 0 < C.xAmount :=
  mul_pos (mul_pos (mul_pos C.basePrice_pos C.fifthScale_pos) (C.Φ_pos C.vx.le))
    (sub_pos.mpr (C.iv.trans C.vx))

theorem xAmount_lt :
    C.xAmount < C.xPrice C.x * C.fifthScale * C.Φ C.x * (C.x - C.i) :=
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (C.xPrice_gt C.vx) C.fifthScale_pos) (C.Φ_pos C.vx.le)) (sub_pos.mpr (C.iv.trans C.vx))

theorem xFloor_lt : C.xFloor < -C.endZ C.x := by
  have hk := sub_pos.mpr C.xk
  have hn := sub_pos.mpr C.xn
  have hh := sub_pos.mpr C.xh
  have he := (lt_add_of_pos_right _ C.evenRoom_pos).trans
    (C.even_charge (C.vpos.trans C.vx).le)
  have hf := mul_lt_mul C.xAmount_lt (sub_le_sub_right C.kY.le C.x) hk
    (C.xAmount_pos.trans C.xAmount_lt).le
  have hp := mul_pos (mul_pos C.xAmount_pos hk) hh
  have hb := mul_lt_mul_of_pos_right hf hh
  have hs := hb.trans (lt_mul_of_one_lt_right (hp.trans hb) (C.lastRatio_gt C.xq))
  have hz := mul_lt_mul hs he.le (sub_pos.mpr C.xN) (hp.trans hs).le
  apply lt_of_mul_lt_mul_right _ (mul_pos hk hn).le
  rw [← mul_assoc (-C.endZ C.x) (C.k - C.x),C.sixth_value]
  have heq : C.xFloor * ((C.k - C.x) * (C.n - C.x)) = C.xAmount * (C.k - C.x) * (C.h - C.x) * (C.N - C.x) := by
    unfold xFloor
    field_simp
  rwa [heq]

theorem sixth_tilt_bound :
    C.sixthTilt < C.backPt C.h * ((C.h - C.x) / (C.n - C.x)) := by
  apply mul_lt_mul_of_pos_left _ (C.backPt_pos C.vh)
  rw [div_lt_div_iff₀ (sub_pos.mpr C.kn) (sub_pos.mpr C.xn)]
  linarith only [mul_pos (sub_pos.mpr C.xk) (sub_pos.mpr C.hn)]

theorem sixth_N :
    (C.N - C.v) * (1 - C.chord.S * C.normPt C.x) < C.N - C.x := by
  have hp := sub_pos.mpr C.vp
  have hu := C.lateUnit_pos
  change (C.N - C.v) * (1 - C.backPt C.p * C.normPt C.x) < _
  unfold backPt normPt
  field_simp
  linarith only [mul_pos (sub_pos.mpr C.pN) (sub_pos.mpr C.vx)]


end SPR.N9.FreePin.Layout
end
