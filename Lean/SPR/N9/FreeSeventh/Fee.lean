import SPR.N9.FreeSeventh.Length
import SPR.N9.FreeInterior.SixBill

/-!
# Linear joint budgets with the exact same tilt and scale
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def yFee := C.yCost * C.yLate / C.lateUnit
def yWidth := (C.n - C.oddPivot) / C.lateUnit

theorem yWidth_pos : 0 < C.yWidth :=
  div_pos (sub_pos.mpr (C.oddPivot_lt.trans C.kn)) C.lateUnit_pos

theorem yFee_pos : 0 < C.yFee :=
  div_pos (mul_pos C.yCost_pos C.yLate_pos) C.lateUnit_pos

theorem y_span : C.ySpan = (C.y - C.n) / C.lateUnit := by
  have hu := C.lateUnit_pos
  rw [ySpan,normPt,div_sub_one hu.ne']
  unfold lateUnit
  ring

theorem yWidth_eq :
    C.yWidth = 1 - C.normPt C.k + C.oddRoom / C.lateUnit := by
  have := C.lateUnit_pos
  unfold yWidth normPt
  field_simp
  unfold oddRoom lateUnit oddPivot
  ring

theorem yFee_eq :
    C.scaleZ * (C.yCost * C.yLength * C.yLate) =
      C.yFee * (C.yWidth * C.seventhTilt + C.chord.L * C.ySpan) := by
  rw [C.y_span]
  change _ = C.yFee * (C.yWidth * C.seventhTilt + C.backPt C.h * ((C.y - C.n) / C.lateUnit))
  have := C.lateUnit_pos
  have := sub_pos.mpr C.kn
  unfold scaleZ yLength yFee yWidth seventhTilt
  field_simp

theorem seventh_price :
    C.vPrice * C.normPt C.k + C.yFee * (C.yWidth * C.seventhTilt + C.chord.L * C.ySpan) <
      C.chord.offset - C.chord.rebate + C.chord.d * C.chord.L * C.ySpan := by
  rw [← C.yFee_eq]
  exact (add_lt_add C.fifth_bill C.yMeasure_lt).trans C.seventh_cap

theorem rebate_pos : 0 < C.chord.rebate :=
  mul_pos (sub_pos.mpr C.priceSlope_lt) (sub_pos.mpr C.chord.co)

/-- The secant may have either sign. Only comparison with the actual
positive yFee is needed to eliminate the position of the seventh contact. -/
theorem seventh_short (hd : C.chord.d ≤ C.yFee) :
    C.vPrice * C.normPt C.k + C.yFee * C.yWidth * C.seventhTilt <
      C.chord.offset - C.chord.rebate := by
  have ht := mul_le_mul_of_nonneg_right hd
    (mul_pos (one_pos.trans C.chord.lo) C.ySpan_pos).le
  linarith only [C.seventh_price,ht]


end SPR.N9.FreePin.Layout
end
