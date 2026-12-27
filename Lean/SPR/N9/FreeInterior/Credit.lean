import SPR.N9.FreeInterior.Ratio

/-!
# Retaining the odd quotient at k in the fifth and sixth payments
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def sixthTilt := C.backPt C.h * ((C.h - C.k) / (C.n - C.k))
def seventhTilt := C.backPt C.h * ((C.n - C.h) / (C.n - C.k))
def sixthPrize (t : ℝ) := C.Φ t * ((t - C.i) / (t - C.v))

theorem sixthTilt_pos : 0 < C.sixthTilt :=
  mul_pos (C.backPt_pos C.vh) (div_pos (sub_pos.mpr C.kh) (sub_pos.mpr C.kn))
theorem seventhTilt_pos : 0 < C.seventhTilt :=
  mul_pos (C.backPt_pos C.vh) (div_pos (sub_pos.mpr C.hn) (sub_pos.mpr C.kn))

theorem shared_tilt : C.sixthTilt + C.normPt C.k * C.seventhTilt = 1 := by
  have := sub_pos.mpr C.vh
  have := sub_pos.mpr C.kn
  have := C.lateUnit_pos
  unfold sixthTilt seventhTilt normPt backPt
  field_simp
  unfold lateUnit
  ring

theorem total_tilt : C.sixthTilt + C.seventhTilt = C.backPt C.h := by
  have := sub_pos.mpr C.kn
  unfold sixthTilt seventhTilt
  field_simp
  ring

theorem sixthTilt_lt : C.sixthTilt < 1 :=
  (lt_add_of_pos_right _ (mul_pos (C.normPt_pos C.vk) C.seventhTilt_pos)).trans_eq C.shared_tilt

theorem sixthPrize_pos {t : ℝ} (ht : C.v < t) : 0 < C.sixthPrize t :=
  mul_pos (C.Φ_pos ht.le) (div_pos (sub_pos.mpr (C.iv.trans ht)) (sub_pos.mpr ht))

/-- Stronger than bounding the early ratio at v. The loss at x is paid
by the same factor m / X that occurs at the fifth reading. -/
theorem joint_odd_price {D : ℝ} (hd : 0 < D) (hb : D ≤ C.lateScale) :
    1 + D * C.sixthPrize C.k < (C.k - C.v) / (C.x - C.v) + D * C.sixthPrize C.x := by
  have hx := sub_pos.mpr C.vx
  have hk := sub_pos.mpr C.vk
  have hh := mul_lt_mul_of_pos_right (C.lateScale_limit hd.le hb) (sub_pos.mpr C.xk)
  have he := mul_lt_mul_of_pos_left C.Φ_cross hd
  unfold sixthPrize
  field_simp
  linarith only [hh,he]

theorem weight_credit :
    C.vPrice + C.basePrice * (C.lateScale * C.sixthTilt * C.sixthPrize C.k) <
      C.vPrice * ((C.k - C.v) / (C.x - C.v)) + C.basePrice * (C.lateScale * C.sixthTilt * C.sixthPrize C.x) := by
  have h := C.joint_odd_price (mul_pos C.lateScale_pos C.sixthTilt_pos)
    (mul_lt_of_lt_one_right C.lateScale_pos C.sixthTilt_lt).le
  have he := mul_lt_mul_of_pos_left h C.basePrice_pos
  have hd := (one_lt_div (sub_pos.mpr C.vx)).mpr (sub_lt_sub_right C.xk C.v)
  have hp : C.basePrice < C.vPrice := lt_mul_of_one_lt_right C.basePrice_pos C.fifthShape_gt
  linarith only [he,mul_pos (sub_pos.mpr hd) (sub_pos.mpr hp)]


end SPR.N9.FreePin.Layout
end
