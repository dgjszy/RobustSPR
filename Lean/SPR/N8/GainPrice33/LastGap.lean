import SPR.N8.GainPrice33.Reserve

/-!
# Paying for the first lower positive root with the last even gap
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem Ωpay : R.debit ≤ R.C * R.Ω := by
  have he := mul_nonneg (add_nonneg (add_nonneg H.Yp.le H.ip.le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) H.τp)) H.slack
  have h := (le_add_of_nonneg_left he).trans H.paid
  rw [mul_comm R.C]
  exact h.trans (mul_le_mul (sub_nonneg.mp H.slack)
    (sub_le_sub_left H.Y1.le _) (sub_pos.mpr H.Yδ).le H.Ωpos.le)

omit H in
theorem r_sq (p : R.AtPi) : R.r ^ 2 ≤ R.T := by
  rw [p.prod, sq]
  exact mul_le_mul_of_nonneg_left p.less p.rp.le

theorem r_pay (p : R.AtPi) :
    R.T * (1 + R.i) ≤ R.debit * (2 - R.i) := by
  have hf := H.free_pos
  have he := p.less
  have hc := p.short
  unfold Frame.free at hf
  unfold Frame.r at he
  unfold Frame.C at hc
  exact (mul_le_mul_of_nonneg_left (by linarith only [he, hf, H.Y1] :
    1 + R.i ≤ R.γ + R.τ) H.Tp.le).trans (H.debit.trans (mul_le_mul_of_nonneg_left
      (by linarith only [hc]) H.debit_pos.le))

theorem r_small (p : R.AtPi) (h : 4 * R.debit < R.i ^ 2) :
    4 * R.r * (1 + R.i) ≤ 3 * R.i := by
  have hi := H.ip
  have h₀ := (mul_le_mul_of_nonneg_right (r_sq p)
    (add_pos one_pos hi).le).trans (H.r_pay p)
  have h₁ := mul_lt_mul_of_pos_right h (show 0 < 2 - R.i by linarith only [H.i1])
  have h₂ : 4 * R.r ^ 2 * (1 + R.i) < R.i ^ 2 * (2 - R.i) := by linarith only [h₀, h₁]
  have h₃ := mul_lt_mul_of_pos_right h₂ (add_pos one_pos hi)
  have h₄ := mul_nonneg (sq_nonneg R.i) (sq_nonneg (2 * R.i - 1))
  by_contra! h₅
  linarith only [h₃, h₄, mul_pos (sub_pos.mpr h₅)
    (add_pos ((by positivity : 0 < 3 * R.i).trans h₅) (by positivity : 0 < 3 * R.i))]

/-- The two ways of paying the even debit give the uniform quarter square. -/
theorem Ω_lower (p : R.AtPi) : R.i ^ 2 / 4 ≤ R.C * R.Ω := by
  apply le_trans _ H.Ωpay
  by_contra! h
  have hi := H.ip
  have h₀ := H.r_small p (by linarith only [h])
  have h₁ : R.r < 3 / 8 := by
    have h₂ : (4 * R.r - 3 / 2) * (1 + R.i) < 0 := by linarith only [h₀, H.i1]
    linarith only [neg_of_mul_neg_left h₂ (add_pos one_pos hi).le]
  have h₂ : R.i * (1 / 4 + R.i) ≤ R.B * (1 + R.i) := by
    unfold Frame.r at h₀
    linarith only [h₀]
  have h₃ : 5 / 8 < R.γ - R.i := by
    have hf := H.free_pos
    unfold Frame.free at hf
    unfold Frame.r at h₁
    linarith only [h₁, hf, H.Y1]
  have h₄ := mul_lt_mul_of_pos_left h₃ (mul_pos H.Bp (add_pos one_pos hi))
  have h₅ := H.r_pay p
  have hd : R.debit + R.T = R.B * (R.γ - R.i) := sub_add_cancel _ _
  linarith only [h₂, h₄, h₅, h, congrArg (fun t => t * (1 + R.i)) hd,
    mul_pos hi (sub_pos.mpr H.i1), hi]

end Valid

end
end SPR.N8.Tail33
