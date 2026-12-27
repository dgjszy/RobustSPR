import SPR.N8.Enter12.Map

/-!
# Homogeneous transport of the price and its late restrictions
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem head_cost (he : B.π ≤ B.s) : Head12.Late B.head := by
  have hu := H.unitᵢ_pos
  refine ⟨H.eta_gt he, ?_, ?_, ?_⟩
  · simp only [Frame.head, Frame.normE, ← sub_div, sub_sub_sub_cancel_right,
      div_div_div_cancel_right₀ hu.ne']
    exact H.rate_η he
  · simp only [Frame.head, Frame.normE, ← sub_div, sub_sub_sub_cancel_right,
      div_mul_div_comm, div_div_div_cancel_right₀ hu.ne',
      div_div_div_cancel_right₀ (mul_pos hu hu).ne']
    simpa only [div_mul_div_comm] using H.eta_lower he
  · simp only [Frame.head, Frame.normE, ← sub_div, sub_sub_sub_cancel_right,
      ← add_div, div_mul_div_comm]
    exact div_lt_div_of_pos_right (H.eta_span he) (mul_pos hu hu)

theorem head_charge (v : ℝ) :
    B.head.charge ((B.η - v) / B.unitᵢ) = B.charge v := by
  simp only [Head12.Frame.charge, Frame.head, Frame.normE, ← add_div,
    sub_add_sub_cancel, div_div_div_cancel_right₀ H.unitᵢ_pos.ne', Frame.charge]

theorem head_z : B.head.charge B.head.d * (B.head.c * B.head.d) <
    B.head.r * B.head.s * B.head.i := by
  have hu := H.unitᵢ_pos
  rw [H.head_i]
  rw [show B.head.d = (B.η - B.z) / B.unitᵢ from rfl, H.head_charge]
  simp only [Frame.head, Frame.normZ]
  field_simp
  linarith only [H.charge_z]

theorem head_q :
    B.head.charge (B.head.d - B.head.q) *
      ((B.head.c - B.head.q) * (B.head.d - B.head.q)) * B.head.q <
      (B.head.q - B.head.r) * (B.head.s - B.head.q) *
        (B.head.ρ - B.head.q) * (B.head.π - B.head.q) *
      B.head.Rq := by
  have hu := H.unitᵢ_pos
  rw [show B.head.d - B.head.q = (B.η - B.a) / B.unitᵢ by
    simp only [Frame.head, Frame.normZ, ← sub_div, sub_sub_sub_cancel_right], H.head_charge]
  simp only [Frame.head, Frame.normZ, ← sub_div, sub_sub_sub_cancel_right]
  field_simp
  linarith only [H.charge_a]

end Valid

end
end SPR.N8.Data33
