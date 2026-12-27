import SPR.N9.FreeBoost.Read

/-!
# Three effects of varying the actual fourth weak root are retained simultaneously
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem boosted_credit :
    C.normPt C.x * (C.vFactor * C.vPrice + C.kFactor * C.kDue) <
      C.vFactor * (C.vPrice * C.normPt C.k) + C.kFactor * (C.normPt C.x * C.xDue) := by
  have he := mul_lt_mul_of_pos_left C.credit_normal C.kFactor_pos
  have hx := mul_pos (mul_pos (sub_pos.mpr C.kFactor_lt) C.vPrice_pos)
    (sub_pos.mpr (C.normPt_mono C.xk))
  linarith only [he,hx]

theorem boosted_six :
    C.vFactor * C.vPrice * (1 - C.chord.T * C.normPt C.k) + C.kFactor * C.kDue <
      C.lifted.pivot := by
  have h := C.lifted_six
  rw [C.sixth_fee_eq] at h
  have ht := sub_pos.mpr (C.chord.before_T (C.normPt_pos C.vx) (C.earlier_bound C.xp'))
  have hv := mul_lt_mul_of_pos_left C.fifth_with_factor ht
  apply lt_of_mul_lt_mul_left _ (C.normPt_pos C.vx).le
  linarith only [h,hv,C.xDue_with_factor,C.boosted_credit]

theorem boosted_seven :
    C.vFactor * C.vPrice * C.normPt C.k + C.yFee * (C.yWidth * C.seventhTilt + C.chord.L * C.ySpan) <
      C.lifted.offset - C.lifted.rebate + C.lifted.d * C.chord.L * C.ySpan := by
  rw [← C.yFee_eq,mul_assoc C.vFactor]
  exact (add_lt_add C.fifth_with_factor C.yMeasure_lt).trans C.lifted_seven

theorem boosted_short (hd : C.lifted.d ≤ C.yFee) :
    C.vFactor * C.vPrice * C.normPt C.k + C.yFee * C.yWidth * C.seventhTilt <
      C.lifted.offset - C.lifted.rebate := by
  have he := mul_le_mul_of_nonneg_right hd
    (mul_pos (one_pos.trans C.chord.lo) C.ySpan_pos).le
  linarith only [C.boosted_seven,he]

theorem boosted_slope :
    C.lifted.d * C.chord.S =
      1 - (1 - C.chord.d * (C.chord.S - C.chord.T)) * (1 + C.chordLengthRatio) + C.chord.d * C.chord.T := by
  have he : 1 - C.chord.d * (C.chord.S - C.chord.T) = C.relRate C.p := C.slope_eq
  change (C.chord.d - C.liftSlope) * C.chord.S = _
  rw [sub_mul,liftSlope,div_mul_cancel₀ _ C.chord.sp.ne',← he]
  ring


end SPR.N9.FreePin.Layout
end
