import SPR.N8.GainPrice33.Frame

/-!
# The discount from the early physical zero in the y observation
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem factor_y (p : R.AtPi) :
    R.f R.y * (R.y - R.A) / R.y = 1 - R.r / (R.y + R.τ) := by
  have ha := sub_pos.mpr H.Ay
  have hy := H.yp
  have ht := H.τp
  rw [Frame.f, p.prod, Frame.r]
  field_simp
  ring

theorem gain_y (p : R.AtPi) (hy : 1 ≤ R.χ R.y) :
    R.discount * R.b R.n / (R.y - R.k) * (R.δ - R.y) < R.line R.y / R.y := by
  have hp := H.bpos H.np
  have h₁ := mul_lt_mul_of_pos_right (H.bmono H.np H.ny) H.discount_pos
  have h₂ := mul_le_mul_of_nonneg_left (H.discount_bound p) (H.bpos H.yp).le
  rw [← H.factor_y p] at h₂
  have h₃ := h₁.trans_le h₂
  have h₄ := (mul_pos hp H.discount_pos).trans h₃
  have h₅ := h₃.trans_le (le_mul_of_one_le_left h₄.le hy)
  have h₆ : 1 < (R.y - R.γ) / (R.y - R.n) :=
    (one_lt_div (sub_pos.mpr H.ny)).mpr (sub_lt_sub_left H.gn _)
  have h₇ := h₅.trans (lt_mul_of_one_lt_right ((mul_pos hp H.discount_pos).trans h₅) h₆)
  rw [H.atY]
  convert mul_lt_mul_of_pos_right (div_lt_div_of_pos_right h₇ (sub_pos.mpr H.ky))
    (sub_pos.mpr H.yδ) using 1 <;> ring

theorem gain_nth (p : R.AtPi) (hy : 1 ≤ R.χ R.y) :
    R.D * (R.discount / R.O * (R.N * R.b R.n / (R.n - R.k))) <
      R.step * (R.Y / R.y - R.M R.y) := by
  have h₁ := mul_lt_mul_of_pos_left (H.gain_y p hy)
    (mul_pos H.stepPos (div_pos H.Np H.Op))
  have ht := H.yp
  have hk := sub_pos.mpr H.ky
  have hd := sub_pos.mpr H.yδ
  convert h₁ using 1
  · unfold Frame.D Frame.step
    field_simp
  · rw [mul_assoc, ← mul_div_assoc, ← H.difference H.hy.ne H.yl, sub_div,
      mul_div_cancel_left₀ _ ht.ne']

end Valid

end
end SPR.N8.Tail33
