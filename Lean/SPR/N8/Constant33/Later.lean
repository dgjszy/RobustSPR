import SPR.N8.Constant33.Single

/-!
# Transferring the two late prices in the single - pole comparison
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem p_below (h : R.Level) :
    R.O * R.Y / R.γ < R.single R.p := by
  have h₂ := H.f_gt H.Apt
  have h₃ : 1 < R.amp R.p * R.f R.p :=
    h₂.trans_le (le_mul_of_one_le_left (one_pos.trans h₂).le h.p)
  have hd : R.δ < (R.δ - R.p) / (R.N - R.p) * R.N := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (sub_pos.mpr H.pN)]
    linarith only [mul_pos H.pp (sub_pos.mpr H.Nd)]
  have hm := mul_lt_mul_of_pos_right
    (H.product.trans (mul_lt_mul_of_pos_left
      (hd.trans (lt_mul_of_one_lt_left (H.δp.trans hd) h₃)) H.γp))
    (sub_pos.mpr H.γpt)
  have heq := congrArg (fun x => R.γ * x) (H.single_eq H.pl H.hpt.ne)
  rw [H.Fend (.inl rfl)] at heq
  rw [div_lt_iff₀ H.γp]
  apply lt_of_mul_lt_mul_right _ H.pp.le
  linarith only [heq, hm]

theorem flat_y_floor (hχ : 1 ≤ R.amp R.y) :
    R.b R.n * (R.n - R.v) / (R.n * (R.y - R.k)) * (R.δ - R.y) < R.F R.y / R.y := by
  have hab := sub_pos.mpr H.Ay
  have hky := sub_pos.mpr H.ky
  have hny := sub_pos.mpr H.ny
  have hnf := H.f_gt H.Ay
  have h₁ : R.b R.n < R.amp R.y * R.f R.y * R.b R.y :=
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
  rw [H.Fy, div_mul_eq_div_div]
  convert mul_lt_mul_of_pos_right hl (sub_pos.mpr H.yδ) using 1 <;> ring


theorem flat_y_price (h : R.Level) :
    R.D * R.I < R.step * (R.single R.p - R.single R.y) := by
  have h₁ := mul_lt_mul_of_pos_left (H.flat_y_floor h.y) (mul_pos H.stepPos H.Np)
  have hy := H.yp
  have hk := sub_pos.mpr H.ky
  have hd := sub_pos.mpr H.yδ
  have h₂ : R.D * (R.E / R.n * (R.N * R.b R.n / (R.n - R.k))) <
      R.step * (R.O * R.Y / R.y - R.single R.y) := by
    convert h₁ using 1
    · unfold Frame.D Frame.step Frame.E
      field_simp
    · rw [mul_assoc, ← mul_div_assoc, ← H.single_eq H.yl H.hy.ne, sub_div,
        mul_div_cancel_left₀ _ hy.ne']
  have h₃ : R.I < R.E / R.n * (R.N * R.b R.n / (R.n - R.k)) := by
    convert mul_lt_mul_of_pos_left H.atN_unit (div_pos H.Ep H.np) using 1
    unfold Frame.I
    rw [div_mul_div_comm]
    ring
  apply (mul_lt_mul_of_pos_left h₃ H.Dp).trans
  apply h₂.trans
  apply mul_lt_mul_of_pos_left _ H.stepPos
  exact sub_lt_sub_right ((div_lt_div_of_pos_left (mul_pos H.Op H.Yp)
    H.γp H.γy).trans (H.p_below h)) _

end Valid

end
end SPR.N8.Tail33
