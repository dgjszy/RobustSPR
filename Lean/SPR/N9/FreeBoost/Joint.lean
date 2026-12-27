import SPR.N9.FreeBoost.Early

/-!
# One nonnegative variable in the two linear costs and the early product
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

open FreeChord
def endSlopePrice := C.chordLengthRatio / C.chord.S
def rootWeight := C.chord.T * C.normPt C.k

theorem endSlopePrice_pos : 0 < C.endSlopePrice := div_pos C.chordLengthRatio_pos C.chord.sp

theorem endSlopePrice_eq : C.endSlopePrice * C.chord.S = C.chordLengthRatio :=
  div_mul_cancel₀ _ C.chord.sp.ne'

theorem lift_eq : C.liftSlope = C.endSlopePrice * C.relRate C.p := by
  rw [liftSlope,endSlopePrice,div_mul_eq_mul_div]

theorem lifted_offset :
    C.lifted.offset = C.chord.offset - C.endSlopePrice * C.relRate C.p * (C.chord.L - C.chord.S) := by
  change 1 + (C.chord.d - C.liftSlope) * (C.chord.L - C.chord.S) = _
  rw [C.lift_eq,Chord.offset]
  ring

theorem lifted_pivot :
    C.lifted.pivot = C.chord.pivot-
      (1 - C.chord.C * C.chord.S) * (C.endSlopePrice * C.relRate C.p * (C.chord.L - C.chord.S)) := by
  rw [Chord.pivot,C.lifted_offset]
  change (1 - C.chord.C * C.chord.S)*_+C.chord.C * (C.chord.L - C.chord.T) = _
  rw [Chord.pivot]
  ring

theorem rootWeight_lt : C.rootWeight < 1 :=
  (mul_lt_mul_of_pos_left ((C.normPt_mono C.kn).trans_eq C.normPt_n)
    C.chord.tp).trans_le (by simpa only [mul_one] using C.chord.to_one.le)

/-- Necessary condition before any estimate of the three prices s, B, and K. -/
theorem sixth_joint :
    C.payFactor * ((1 + C.endSlopePrice * C.chord.S) * C.vPrice * (1 - C.rootWeight)+
      (1 + C.endSlopePrice * C.chord.S * (1 - C.rootWeight)) * C.thirdCoeff * (1 - C.normPt C.k * C.seventhTilt))+
      (1 - C.chord.C * C.chord.S) * (C.endSlopePrice * C.relRate C.p * (C.chord.L - C.chord.S)) <
      C.chord.pivot := by
  have h := C.boosted_six
  rw [C.vFactor_eq,C.kFactor_eq,C.lifted_pivot] at h
  have he : C.thirdCoeff * (1 - C.normPt C.k * C.seventhTilt) = C.kDue := by
    rw [show 1 - C.normPt C.k * C.seventhTilt = C.sixthTilt by linarith only [C.shared_tilt]]
    unfold kDue thirdCoeff
    ring
  rw [C.endSlopePrice_eq,mul_assoc (1+_ * _) C.thirdCoeff,he,rootWeight]
  linarith only [h]

theorem seventh_joint (hd : C.chord.d ≤ C.yFee) :
    C.payFactor * (1 + C.endSlopePrice * C.chord.S) * C.vPrice * C.normPt C.k+
      C.yFee * C.yWidth * C.seventhTilt + C.endSlopePrice * C.relRate C.p * (C.chord.L - C.chord.S) <
      C.chord.offset := by
  have he : C.lifted.d ≤ C.yFee := (sub_lt_self C.chord.d C.liftSlope_pos).le.trans hd
  have hh := C.boosted_short he
  have hp : 0 < C.lifted.rebate := mul_pos (sub_pos.mpr C.lifted_lt) (sub_pos.mpr C.lifted.co)
  rw [C.lifted_offset,C.vFactor_eq] at hh
  rw [C.endSlopePrice_eq]
  linarith only [hp,hh]


end SPR.N9.FreePin.Layout
end
