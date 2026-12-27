import SPR.N9.FreeInterior.Sixth

/-!
# Combining the fifth and sixth lower bounds before eliminating the interior position
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def xDue := C.basePrice * (C.lateScale * C.sixthTilt * C.sixthPrize C.x)
def kDue := C.basePrice * (C.lateScale * C.sixthTilt * C.sixthPrize C.k)

theorem xDue_paid :
    C.normPt C.x * C.xDue * (1 - C.chord.S * C.normPt C.x) < C.scaleZ * C.xFloor := by
  have hu := C.lateUnit_pos
  have hx := sub_pos.mpr C.vx
  have hp := sub_pos.mpr (C.earlier_bound C.xp')
  have hh := mul_lt_mul C.sixth_tilt_bound C.sixth_N.le (mul_pos (sub_pos.mpr C.vN) hp)
    (C.sixthTilt_pos.trans C.sixth_tilt_bound).le
  have he := mul_lt_mul_of_pos_left hh (div_pos C.xAmount_pos (sq_pos_of_pos hu))
  refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq he ?_)
  · unfold xDue lateScale sixthPrize xAmount
    generalize (1 - C.chord.S * C.normPt C.x) = W
    unfold normPt
    field_simp
  · unfold scaleZ xFloor
    ring

theorem xDue_lt :
    C.normPt C.x * C.xDue < -C.measureZ C.x / (1 - C.chord.S * C.normPt C.x) := by
  rw [lt_div_iff₀ (sub_pos.mpr (C.earlier_bound C.xp')),C.measure_eq,← mul_neg]
  exact C.xDue_paid.trans (mul_lt_mul_of_pos_left C.xFloor_lt C.scaleZ_pos)

theorem credit_normal :
    C.normPt C.x * (C.vPrice + C.kDue) <
      C.vPrice * C.normPt C.k + C.normPt C.x * C.xDue := by
  have hx := sub_pos.mpr C.vx
  have he := mul_lt_mul_of_pos_left C.weight_credit (C.normPt_pos C.vx)
  have hi : C.normPt C.x * (C.vPrice * ((C.k - C.v) / (C.x - C.v))) = C.vPrice * C.normPt C.k := by
    unfold normPt
    field_simp
  rw [mul_add,mul_add (C.normPt C.x) (C.vPrice*_ ),hi] at he
  rw [mul_add]
  exact he

theorem sixth_fee_eq :
    (1 - C.chord.T * C.normPt C.x) * C.chordBill C.x =
      (1 - C.chord.T * C.normPt C.x) * C.measureZ C.v+
        -C.measureZ C.x / (1 - C.chord.S * C.normPt C.x) := by
  have hh := sub_pos.mpr (C.chord.before_T (C.normPt_pos C.vx) (C.earlier_bound C.xp'))
  rw [chordBill,mul_add,← div_div,mul_div_cancel₀ _ hh.ne']

/-- There is just one right - hand side, independent of the location of x. -/
theorem sixth_price :
    C.vPrice * (1 - C.chord.T * C.normPt C.k) + C.kDue < C.chord.pivot := by
  have h := C.sixth_cap
  rw [C.sixth_fee_eq] at h
  have ht := sub_pos.mpr (C.chord.before_T (C.normPt_pos C.vx) (C.earlier_bound C.xp'))
  have hv := mul_lt_mul_of_pos_left C.fifth_bill ht
  apply lt_of_mul_lt_mul_left _ (C.normPt_pos C.vx).le
  linarith only [h,hv,C.xDue_lt,C.credit_normal]


end SPR.N9.FreePin.Layout
end
