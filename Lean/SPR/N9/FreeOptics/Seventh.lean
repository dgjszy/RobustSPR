import SPR.N9.FreeOptics.Secant
import SPR.N9.FreeSeventh.Affine

/-!
# Applying the same secant to the true seventh price
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def yAmplitude := C.fifthScale * (C.normPt C.N - 1) / (1 - C.chord.S)

theorem yAmplitude_gt : C.lateScale < C.yAmplitude := by
  have ht : 1 < C.chord.S * C.normPt C.N := by
    have h : C.chord.S * C.normPt C.p = 1 := C.backPt_inv C.vp
    exact h.symm.trans_lt (mul_lt_mul_of_pos_left (C.normPt_mono C.pN) C.chord.sp)
  rw [yAmplitude,lt_div_iff₀ (sub_pos.mpr C.chord.so),lateScale,mul_assoc]
  exact mul_lt_mul_of_pos_left (by linarith only [ht]) C.fifthScale_pos

theorem yAmplitude_ge :
    (C.lateScale - 1) / (1 - C.chord.S) ≤ C.yAmplitude := by
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr C.chord.so).le
  unfold lateScale
  linarith only [C.scale_ceiling]

theorem yAmplitude_eq :
    C.yFee = C.yAmplitude * (C.relRate C.y / (1 - C.chord.T)) := by
  have h₁ := sub_pos.mpr C.chord.so
  have h₂ := sub_pos.mpr C.chord.to_one
  have hu := C.lateUnit_pos
  unfold yFee yAmplitude yCost yLate normPt
  field_simp
  unfold lateUnit
  ring

theorem yFee_floor {ε : ℝ} (hε : 1 - ε * (1 - C.chord.T) ≥ 0)
    (hh : (1 - ε * (1 - C.chord.T)) * C.leadingPart C.q < C.leadingPart C.y) :
    C.yAmplitude * ((1 / (1 - C.chord.T) - ε) * (1 + C.angleRise * C.relativeSpan)) < C.yFee := by
  rw [C.yAmplitude_eq]
  apply mul_lt_mul_of_pos_left _ (C.lateScale_pos.trans C.yAmplitude_gt)
  rw [lt_div_iff₀ (sub_pos.mpr C.chord.to_one)]
  refine lt_of_eq_of_lt ?_ (C.relRate_lower C.vy.le C.yp.le hε hh)
  have := sub_pos.mpr C.chord.to_one
  field_simp


end SPR.N9.FreePin.Layout
end
