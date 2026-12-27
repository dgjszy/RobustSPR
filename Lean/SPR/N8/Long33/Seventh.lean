import SPR.N8.Long33.Transfer

/-!
# Discount from the seventh reading in the original pole comparison
-/

namespace SPR.N8.Tail33

noncomputable section

open Lane33

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem y_floor (hχ : 1 ≤ R.χ R.y) :
    R.b R.n * (R.n - R.v) / (R.n * (R.y - R.k)) * (R.δ - R.y) < R.line R.y / R.y := by
  have hab := sub_pos.mpr H.Ay
  have hky := sub_pos.mpr H.ky
  have hny := sub_pos.mpr H.ny
  have hnf := H.f_gt H.Ay
  have h₁ : R.b R.n < R.χ R.y * R.f R.y * R.b R.y :=
    (H.bmono H.np H.ny).trans (lt_mul_of_one_lt_left (H.bpos H.yp)
      (hnf.trans_le (le_mul_of_one_le_left (one_pos.trans hnf).le hχ)))
  have h₂ : (R.n - R.v) / R.n < (R.y - R.A) / R.y := by
    rw [div_lt_div_iff₀ H.np H.yp]
    linarith only [mul_lt_mul_of_pos_right H.Av H.np, mul_lt_mul_of_pos_left H.ny H.vp]
  have h₃ := mul_lt_mul_of_pos h₁ h₂ (H.bpos H.np)
    (div_pos hab H.yp)
  have h₄ := div_lt_div_of_pos_right h₃ hky
  have h₅ : 1 < (R.y - R.γ) / (R.y - R.n) :=
    (one_lt_div hny).mpr (sub_lt_sub_left H.gn R.y)
  have hp := mul_pos ((H.bpos H.np).trans h₁) (div_pos hab H.yp)
  have hl := h₄.trans (lt_mul_of_one_lt_right (div_pos hp hky) h₅)
  rw [H.atY, div_mul_eq_div_div]
  convert mul_lt_mul_of_pos_right hl (sub_pos.mpr H.yδ) using 1 <;> ring

theorem y_price (hχ : 1 ≤ R.χ R.y) :
    R.D * ((R.n - R.v) / (R.n * R.O) * (R.N * R.b R.n / (R.n - R.k))) <
      R.step * (R.Y / R.y - R.M R.y) := by
  have h₁ := mul_lt_mul_of_pos_left (H.y_floor hχ)
    (mul_pos H.stepPos (div_pos H.Np H.Op))
  have hy := H.yp
  have hk := sub_pos.mpr H.ky
  have hd := sub_pos.mpr H.yδ
  convert h₁ using 1
  · unfold Frame.D Frame.step
    field_simp
  · rw [mul_assoc, ← mul_div_assoc, ← H.difference H.hy.ne H.yl, sub_div,
      mul_div_cancel_left₀ _ hy.ne']

theorem y_transfer (hχ : 1 ≤ R.χ R.y) (hp : R.Y / R.γ < R.intercept) :
    R.D * ((R.n - R.v) / (R.n * R.O) * (R.N * R.b R.n / (R.n - R.k))) <
      R.intercept - R.M R.n := by
  apply (H.y_price hχ).trans
  apply lt_trans _ H.step
  apply mul_lt_mul_of_pos_left _ H.stepPos
  exact sub_lt_sub_right ((div_lt_div_of_pos_left H.Yp H.γp H.γy).trans hp) _

end Valid

end
end SPR.N8.Tail33
