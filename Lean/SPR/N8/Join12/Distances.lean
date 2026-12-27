import SPR.N8.Position12.Locate
import SPR.N8.Exposure33.Result

/-!
# Two homogeneous inequalities on the original roots
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem span_original (he : B.π ≤ B.s) :
    (B.p - B.v) * (B.q - B.v) < (B.n - B.v) * (B.l - B.v) := by
  have h := (H.tail_valid H.pivot_ξ).far_span (H.angular he)
  have hp := H.scale_pos H.pivot_ξ
  simp only [Frame.tail, Frame.atCoord, ← sub_div, sub_sub_sub_cancel_right] at h
  field_simp at h
  exact h

theorem pay_at_η :
    B.n - B.η < B.θ * (B.δ - B.η) :=
  (lt_add_of_pos_right _ H.jump_pos).trans
    ((H.payment H.ηp.le).trans_lt (mul_lt_mul_of_pos_left (sub_lt_sub_right H.Nd _) H.θpos))

theorem pay_at_pivot :
    (B.tail B.ξ).n + (B.tail B.ξ).o < (B.tail B.ξ).θ * ((B.tail B.ξ).δ + (B.tail B.ξ).o) := by
  simp only [Frame.tail, Frame.atCoord, Frame.shift, ← add_div, sub_add_sub_cancel,
    ← mul_div_assoc]
  exact div_lt_div_of_pos_right H.pay_at_η (H.scale_pos H.pivot_ξ)

theorem position_original (he : B.π ≤ B.s) :
    (B.n - B.h) * (B.n - B.ξ) * (B.δ - B.v) * (B.q - B.v) <
      (B.h - B.v) * (B.δ - B.η) * (B.n - B.k) * (B.q - B.n) := by
  have ha : (B.tail B.ξ).a = 0 := by simp [Frame.tail]
  have h := (H.tail_valid H.pivot_ξ).locate (H.angular he) ha H.pay_at_pivot
  have hp := H.scale_pos H.pivot_ξ
  simp only [Frame.tail, Frame.atCoord, ← sub_div, sub_sub_sub_cancel_right,
    Frame.shift, ← add_div, sub_add_sub_cancel] at h
  field_simp at h
  linarith only [h]

end Valid

end
end SPR.N8.Data33
