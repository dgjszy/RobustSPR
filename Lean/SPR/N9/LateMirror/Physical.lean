import SPR.N9.LateMirror.Price
import SPR.N9.LateMirror.Read
import SPR.N9.ArcPair.Window

/-!
# The last contact goes beyond the reflection of the third weak quartic root

The result is stated on the terminal frame itself. Both free physical
orientations have this frame, with no assumption on the ordering of h and γ.
-/
namespace SPR.N9.Terminal.Frame
noncomputable section
variable (C : Frame)

/-- Conditional only on the comparison of the two late roots. -/
theorem late_balance (hh : C.h < C.γ) :
    (C.γ - C.h) * (C.p - C.y) * (C.q - C.j) <
      (C.j - C.y) * (C.q - C.h) * (C.q - C.γ) := by
  have hp := C.origin.trans (C.ωα.trans (C.αρ.trans (C.ρc.trans
    (C.cd.trans (C.dx.trans (C.xk.trans C.kh))))))
  exact LateMirror.balance hp hh C.γn C.ny C.yj C.jp (C.pN.trans C.Nδ) C.δq C.ql
    C.trade_rise C.upper_read C.lower_read

/-- A uniform factor greater than one. The third true root has disappeared. -/
theorem reflected_gap :
    6 * (C.j - C.h) < 5 * (C.q - C.j) := by
  have h := C.late_readings
  apply LateMirror.limit h.left h.step h.first_pos h.second_pos
    (sub_pos.mpr C.yj) (sub_lt_sub_left (C.γn.trans C.ny) C.j) h.strict
  intro he
  have hu := C.late_balance (by linarith only [he])
  rw [sub_sub_sub_cancel_left, sub_add_sub_cancel, sub_add_sub_cancel, sub_add_sub_cancel]
  exact hu

/-- All coordinates here precede any subtraction of a true root. -/
theorem reflected_physical :
    6 * (C.D.w 7 - C.D.w 6) < 5 * (C.sevenH.t - C.D.w 7) := by
  simpa only [j, h, q, sub_sub_sub_cancel_right] using C.reflected_gap

end
end SPR.N9.Terminal.Frame
