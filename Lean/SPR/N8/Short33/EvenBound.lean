import SPR.N8.Tail33.Even

/-!
# Bounds from the two independent ordinary even width coefficients
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def κ := R.z * R.C / (R.n + R.C)
def B₀ := R.z * R.C * (R.n + R.C) / (R.C * (R.n + R.C) + R.n * R.z)
def debt (t : ℝ) := t * (t - R.i) / (t + (R.δ - R.i))
def due (t : ℝ) := R.B * (t - R.i) * (R.δ - R.i) / (t + (R.δ - R.i))

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem zC : R.z < R.C := sub_lt_sub_right H.nδ _
theorem Bz : R.B < R.z := by
  have h := H.free_pos
  unfold Frame.free Frame.z at *
  linarith only [H.Y1, H.gn, h]

theorem kp' : 0 < R.κ := div_pos (mul_pos H.zp H.Cp) (add_pos H.np H.Cp)
theorem B₀pos : 0 < R.B₀ :=
  div_pos (mul_pos (mul_pos H.zp H.Cp) (add_pos H.np H.Cp))
    (add_pos (mul_pos H.Cp (add_pos H.np H.Cp)) (mul_pos H.np H.zp))

theorem cost_upper : R.debit < (R.γ - 1 - R.B) * R.C := by
  have hx := mul_nonneg (add_nonneg (add_nonneg H.Yp.le H.ip.le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) H.τp)) H.slack
  apply lt_of_le_of_lt (le_trans (le_add_of_nonneg_left hx) H.paid)
  exact mul_lt_mul_of_pos (sub_lt_sub_right (sub_lt_sub_left H.Y1 _) _)
    (sub_lt_sub_left H.Y1 _) H.free_pos H.Cp

theorem due_γ : R.T ≤ R.due R.γ := by
  rw [Frame.due, le_div_iff₀ (add_pos H.γp (sub_pos.mpr H.iδ))]
  have h := H.debit
  unfold Frame.debit at h
  linarith only [h, mul_nonneg H.Tp.le H.τp]

theorem cost_lower : R.B * R.debt R.γ ≤ R.debit := by
  have h := H.due_γ
  rw [Frame.due, le_div_iff₀ (add_pos H.γp (sub_pos.mpr H.iδ))] at h
  rw [Frame.debt, ← mul_div_assoc, div_le_iff₀ (add_pos H.γp (sub_pos.mpr H.iδ)),
    Frame.debit]
  linarith only [h]

theorem due_n : R.T ≤ R.due R.n := by
  apply H.due_γ.trans
  rw [Frame.due, Frame.due, div_le_div_iff₀ (add_pos H.γp (sub_pos.mpr H.iδ))
    (add_pos H.np (sub_pos.mpr H.iδ))]
  linarith only [mul_pos (mul_pos H.Bp H.δp) (mul_pos (sub_pos.mpr H.iδ) (sub_pos.mpr H.gn))]

theorem debt_growth : R.debt R.n - R.debt R.γ < R.n - R.γ := by
  have hd := sub_pos.mpr H.iδ
  have hn := H.np
  have hg := H.γp
  unfold Frame.debt
  field_simp
  linarith only [mul_pos (mul_pos H.δp hd) (sub_pos.mpr H.gn)]

theorem B_bound : R.B * (R.C + R.debt R.n) < R.z * R.C := by
  have h := mul_lt_mul_of_pos_left H.debt_growth H.Bp
  have he := mul_lt_mul_of_pos_right (H.Bz.trans H.zC) (sub_pos.mpr H.gn)
  rw [Frame.z]
  linarith only [H.cost_lower, H.cost_upper, h, he]

end Valid

end
end SPR.N8.Tail33
