import SPR.N9.ArcRise.Cubic
import SPR.N9.ArcRise.Physical
import SPR.N9.ArcRise.Relax
import SPR.N9.ArcPair.Transfer

/-!
# A cubic-product inequality using only weak roots and the sixth-cell mark

Both charts keep the original positions. Passing back from the translated
root chart increases the offset by the strictly positive first lower root.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Terminal Terminal.Frame
variable (M : Layout) {a : ℝ}

def headGap := M.D.w 7 - M.D.w 5 + M.D.w 4 - M.D.w 3 + M.D.w 2

theorem headGap_over : M.offsetJ < M.headGap := by
  unfold offsetJ headGap j d s c r
  linarith only [M.pos]

theorem headGap_pos : 0 < M.headGap := M.offsetJ_pos.trans M.headGap_over

theorem joint_price :
    0 < ArcRise.bill M.lengthJ M.headGap M.lengthH M.lengthM
      (M.seven.t - M.D.w 7) (M.sevenH.t - M.D.w 7) := by
  have ht := M.arc_bill
  simp only [Frame.j, Frame.l, Frame.h, Frame.p, Frame.q, sub_sub_sub_cancel_right] at ht
  apply ArcRise.relax M.terminal_readings M.offsetJ_pos _ M.headGap_over.le M.gap_compare.le
  simpa only [lengthG, Frame.j, Frame.γ, sub_sub_sub_cancel_right] using! ht

/-- Eliminate both contacts by testing the two symmetric sums at the same a. -/
theorem cubic_product (ha : 0 < a) (he : a ^ 3 ≤ M.lengthJ * (M.lengthH * M.lengthM)) :
    (M.headGap + a) ^ 3 <
      (M.headGap + M.lengthJ) * (M.headGap - M.lengthH) * (M.headGap - M.lengthM) :=
  ArcRise.cubic M.headGap_pos M.terminal_readings.left
    (M.terminal_readings.left.trans M.terminal_readings.step) M.joint_price ha he

theorem joint_interval :
    0 < (M.headGap - M.lengthH - M.lengthM) *
      ((M.seven.t - M.D.w 7) * (M.sevenH.t - M.D.w 7)) -
      M.lengthH * M.lengthM * (M.headGap + (M.seven.t - M.D.w 7) +
        (M.sevenH.t - M.D.w 7)) :=
  ArcRise.interval M.terminal_readings M.headGap_pos M.joint_price M.gap_pos M.gap_compare.le

end
end SPR.N9.FreePin.Layout
