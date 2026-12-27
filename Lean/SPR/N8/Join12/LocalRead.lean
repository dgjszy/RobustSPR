import SPR.N8.Join12.AtEta

/-!
# Transport of the two readings to η
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem estimate_v :
    B.estimate.response (B.normη B.v) = B.U B.v *
      ((B.normη B.v - B.normη B.i) / (B.normη B.v - B.normη B.A)) *
      (B.normη B.Y - B.normη B.v) *
        ((B.normη B.O - B.normη B.v) / (B.normη B.N - B.normη B.v)) := by
  rw [H.normη_resp, H.read_v]
  simp only [Frame.normη, ← sub_div, sub_sub_sub_cancel_right, div_div_div_cancel_right₀
    H.unitη_pos.ne']
  ring

theorem estimate_x :
    -B.estimate.response (B.normη B.x) = B.U B.x *
      (B.θ * (B.normη B.x - B.normη B.ξ) / B.normη B.x) * (B.normη B.x - B.normη B.i) *
      ((B.normη B.Y - B.normη B.x) / (1 - B.normη B.x)) *
      ((B.normη B.O - B.normη B.x) / (B.normη B.n - B.normη B.x)) := by
  rw [H.normη_resp, ← neg_div, H.read_x, ← H.normη_one]
  simp only [Frame.normη, ← sub_div, sub_sub_sub_cancel_right, ← mul_div_assoc,
    div_div_div_cancel_right₀ H.unitη_pos.ne', Frame.oddRatio]
  ring

theorem estimate_span (he : B.π ≤ B.s) :
    (B.estimate.p - B.estimate.v) * (B.estimate.q - B.estimate.v) <
      (B.estimate.n - B.estimate.v) * (B.estimate.l - B.estimate.v) := by
  simp only [Frame.estimate, Frame.normη, ← sub_div, sub_sub_sub_cancel_right, div_mul_div_comm]
  exact div_lt_div_of_pos_right (H.span_original he) (mul_pos H.unitη_pos H.unitη_pos)

theorem estimate_position (he : B.π ≤ B.s) :
    (B.estimate.n - B.estimate.h) * (B.estimate.n - B.estimate.ξ) * (B.estimate.δ - B.estimate.v) *
      (B.estimate.q - B.estimate.v) <
    (B.estimate.h - B.estimate.v) * B.estimate.δ * (B.estimate.n - 1) *
      (B.estimate.q - B.estimate.n) := by
  rw [← H.normη_one]
  simp only [Frame.estimate, Frame.normη, ← sub_div, sub_sub_sub_cancel_right, div_mul_div_comm]
  have hp := H.unitη_pos
  exact div_lt_div_of_pos_right (H.position_original he) (by positivity)

end Valid

end
end SPR.N8.Data33
