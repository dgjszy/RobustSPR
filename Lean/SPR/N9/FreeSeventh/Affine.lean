import SPR.N9.FreeSeventh.Fee

/-!
# Eliminating the seventh mark without imposing the sign of the secant
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

open FreeChord

theorem seventh_slope_bound :
    C.chord.S * C.ySpan < 1 - C.chord.S := by
  have h := C.earlier_bound C.yp
  unfold ySpan
  linarith only [h]

def seventhAdjustment :=
  max (C.chord.d - C.yFee) 0 * C.chord.L * ((1 - C.chord.S) / C.chord.S)

theorem seventh_all :
    C.vPrice * C.normPt C.k + C.yFee * C.yWidth * C.seventhTilt <
      C.chord.offset - C.chord.rebate + C.seventhAdjustment := by
  have hh : C.ySpan < (1 - C.chord.S) / C.chord.S := by
    rw [lt_div_iff₀ C.chord.sp,mul_comm]
    exact C.seventh_slope_bound
  have hl := one_pos.trans C.chord.lo
  have ht := mul_le_mul
    (mul_le_mul_of_nonneg_right (le_max_left (C.chord.d - C.yFee) 0) hl.le)
    hh.le C.ySpan_pos.le (mul_nonneg (le_max_right _ _) hl.le)
  unfold seventhAdjustment
  linarith only [C.seventh_price,ht]

theorem line_L : C.chord.L = 1 + (1 - C.normPt C.k) * C.seventhTilt := by
  change C.backPt C.h = _
  linarith only [C.shared_tilt,C.total_tilt]

def thirdCoeff := C.basePrice * (C.lateScale * C.sixthPrize C.k)
def lineY := 1 + C.chord.d * (1 - C.chord.S)
def lineCoeff := C.chord.C + (1 - C.chord.C * C.chord.S) * C.chord.d
def payCoeff := C.yFee * C.yWidth - C.chord.d * (1 - C.normPt C.k)

theorem thirdCoeff_pos : 0 < C.thirdCoeff :=
  mul_pos C.basePrice_pos (mul_pos C.lateScale_pos (C.sixthPrize_pos C.vk))

theorem joint_lines :
    C.vPrice * (1 - C.chord.T * C.normPt C.k) + C.thirdCoeff <
      (1 - C.chord.C * C.chord.S) * C.lineY + C.chord.C * (1 - C.chord.T)+
        (C.normPt C.k * C.thirdCoeff + (1 - C.normPt C.k) * C.lineCoeff) * C.seventhTilt ∧
    C.vPrice * C.normPt C.k + C.payCoeff * C.seventhTilt <
      C.lineY - C.chord.rebate + C.seventhAdjustment := by
  have hx := C.sixth_price
  have hy := C.seventh_all
  have he : C.kDue = C.thirdCoeff * C.sixthTilt := by unfold kDue thirdCoeff; ring
  rw [he,show C.sixthTilt = 1 - C.normPt C.k * C.seventhTilt by linarith only [C.shared_tilt],
    Chord.pivot,Chord.offset,C.line_L] at hx
  rw [Chord.offset,C.line_L] at hy
  unfold lineY lineCoeff payCoeff
  constructor
  · linarith only [hx]
  · linarith only [hy]


end SPR.N9.FreePin.Layout
end
