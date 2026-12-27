import SPR.N8.High33.Frame

/-!
# The increase in both early prices from the final even gap
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem paidΩ_bound : R.paidΩ ≤ R.Ω / (R.C + R.m) := by
  have h₁ : R.H + R.B < R.γ - R.i := by
    have hf := H.free_pos
    unfold Frame.free at hf
    unfold Frame.H
    linarith only [hf, H.Y1]
  have he : (R.H + R.B) / (1 + R.C + R.H) ≤ R.debt R.γ := by
    apply le_trans (div_le_div_of_nonneg_right h₁.le
      (by have hc := H.Cp;have hh := H.Hp;positivity))
    have hh := H.γ1
    have hi := sub_pos.mpr H.iγ
    rw [Frame.debt, div_le_div_iff₀ (by have hc := H.Cp;have hh := H.Hp;positivity)
      (add_pos H.γp (sub_pos.mpr H.iδ))]
    rw [show 1 + R.C + R.H = 1 + (R.δ - R.i) by unfold Frame.C Frame.H;ring]
    linarith only [mul_pos hi (mul_pos (sub_pos.mpr H.iδ) (sub_pos.mpr hh))]
  have h₂ := (mul_le_mul_of_nonneg_left he H.Bp.le).trans (H.cost_lower.trans H.Ωpay)
  have hc := H.Cp
  have hh := H.Hp
  have h₃ : R.paidΩ ≤ R.Ω / (R.C + R.H) := by
    rw [Frame.paidΩ]
    rw [← mul_div_assoc] at h₂
    field_simp at h₂ ⊢
    linarith only [h₂]
  exact h₃.trans (div_le_div_of_nonneg_left H.Ωpos.le (add_pos hc H.mp)
    (add_le_add le_rfl H.mH.le))

theorem factorQ_bound :
    R.f R.q * ((R.q - R.A) / (R.q - R.i)) ≤ R.factorQ := by
  have hq := H.qp
  have hu := add_pos_of_pos_of_nonneg H.qp H.τp
  have hd := sub_pos.mpr H.Aq
  have hi := sub_pos.mpr H.iq
  have h₁ := div_le_div₀ (mul_pos (add_pos H.Hp H.Bp) H.kp').le H.T_max H.qp
    (le_add_of_nonneg_right H.τp)
  unfold Frame.f Frame.factorQ
  field_simp at h₁ ⊢
  linarith only [h₁]

end Valid

end
end SPR.N8.Tail33
