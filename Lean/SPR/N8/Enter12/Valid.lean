import SPR.N8.Enter12.Cost

/-!
# All early inequalities come from a single physical configuration
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem head_valid (h : Second B) : Head12.Valid B.head := by
  have hu := H.unitᵢ_pos
  refine ⟨H.head_order h, H.head_cost (h.pb.trans H.bs).le, ?_, ?_, ?_, ?_, ?_, ?_,
    H.head_z, H.head_q, ?_⟩
  · rw [B.head_t, H.head_i]
    simp only [Frame.head, Frame.normZ, ← sub_div, sub_sub_sub_cancel_right, div_mul_div_comm]
    exact div_lt_div_of_pos_right H.s_cap (mul_pos hu hu)
  · rw [H.head_i]
    simp only [Frame.head, Frame.normZ, ← add_div, div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right H.far_z hu
  · rw [H.head_i]
    simp only [Frame.head, Frame.normZ, ← sub_div, sub_sub_sub_cancel_right]
    field_simp
    linarith only [H.far_a]
  · simp only [Frame.head, Frame.head_late]
    simp only [Frame.normZ, ← sub_div, sub_sub_sub_cancel_right,
      ← mul_div_assoc]
    exact div_lt_div_of_pos_right H.far_second hu
  · simp only [Frame.head, Frame.head_late]
    simp only [Frame.normZ, ← sub_div, sub_sub_sub_cancel_right,
      ← mul_div_assoc]
    exact div_lt_div_of_pos_right H.far_simple hu
  · simp only [Frame.head, Frame.head_late]
    simp only [Frame.normZ, ← sub_div, sub_sub_sub_cancel_right,
      ← mul_div_assoc, div_div_div_cancel_right₀ hu.ne']
    exact H.far_drop (H.za.trans H.ab) H.bi
  · rw [B.head_t, H.head_i]
    simp only [Frame.head, Frame.normZ, ← sub_div, sub_sub_sub_cancel_right]
    field_simp
    linarith only [H.charge_b h]

end Valid

end
end SPR.N8.Data33
