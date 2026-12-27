import SPR.N8.GainPrice33.LastGap

/-!
# Two lower endpoints used by the price tests
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)
def M₀ := R.n * R.D / (1 - R.D)
def H₀ := (4 * R.n * (1 - R.z) - R.C ^ 2) / (4 * R.n + R.C)
def early := (R.n + 1) * R.D < 1

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)
include H

theorem D_lt (h : R.early) : R.D < 1 :=
  (lt_mul_of_one_lt_left H.Dp (lt_add_of_pos_left _ H.np)).trans h

theorem M₀_lt (h : R.early) : R.M₀ < 1 := by
  rw [Frame.M₀, div_lt_one (sub_pos.mpr (H.D_lt h))]
  unfold Frame.early at h
  linarith only [h]

theorem m_lt (h : R.early) : R.m < R.M₀ := by
  have he := H.s_lt
  rw [Frame.s, div_lt_iff₀ (add_pos H.np H.mp)] at he
  rw [Frame.M₀, lt_div_iff₀ (sub_pos.mpr (H.D_lt h))]
  linarith only [he]

theorem T_paid :
    R.T * R.n ≤ (R.z - R.B) * R.C * (R.δ - R.i) := by
  have hn := H.np
  have hd := sub_pos.mpr H.iδ
  have he : R.B * R.debt R.n < (R.z - R.B) * R.C := by linarith only [H.B_bound]
  apply le_trans (mul_le_mul_of_nonneg_right H.due_n hn.le)
  apply le_trans _ (mul_lt_mul_of_pos_right he hd).le
  unfold Frame.due Frame.debt
  field_simp
  exact le_rfl

theorem H₀_le (p : R.AtPi) : R.H₀ ≤ R.H := by
  rw [Frame.H₀, div_le_iff₀ (add_pos (mul_pos (by norm_num) H.np) H.Cp)]
  have h₁ := (mul_le_mul_of_nonneg_right (r_sq p) H.np.le).trans H.T_paid
  have h₂ := mul_nonneg H.np.le (sq_nonneg (R.r - 2 * (R.z - R.B)))
  have h₃ := sub_pos.mpr H.Bz
  have hc : R.δ - R.i = R.C + R.H := by unfold Frame.C Frame.H;ring
  apply le_of_mul_le_mul_left _ h₃
  rw [hc] at h₁
  have e : R.r = 1 - R.H - R.B := by unfold Frame.r Frame.H;ring
  rw [e] at h₁ h₂
  linarith only [h₁, h₂]

end Valid

end
end SPR.N8.Tail33
