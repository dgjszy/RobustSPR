import SPR.N8.GainPrice33.Reserve

/-!
# Pricing the sixth observation with the unspent gap
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem b₀_pay : R.δ * R.b₀ ≤ R.N * R.b 1 := by
  have hh := H.δp
  have hu := add_pos H.zp H.Hp
  have hd := H.Dp
  have h₀ : R.δ * R.b₀ ≤ R.n := by
    rw [mul_comm, ← le_div_iff₀ hh]
    exact min_le_left _ _
  have h₁ : R.δ * R.b₀ * (1 + R.D * (R.z + R.H)) ≤ R.δ := by
    rw [mul_assoc, mul_le_iff_le_one_right hh, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have h₂ : R.K - R.o < R.D := by
    have he := H.odd.trans (mul_le_of_le_one_left H.Np.le H.θ1)
    unfold Frame.D
    linarith only [H.Nd, he]
  have hp := sub_pos.mpr H.less
  have h₃ : R.o < (R.K - R.o) * (R.z + R.H) := by
    have hs : R.n - R.A < R.z + R.H := by unfold Frame.z Frame.H; linarith only [H.iA]
    exact ((lt_mul_of_one_lt_right H.op H.k1).trans_le H.shift).trans
      (mul_lt_mul_of_pos_left hs hp)
  have h₄ := mul_le_mul_of_nonneg_left h₀ (sub_pos.mpr h₂).le
  have h₅ := mul_le_mul_of_nonneg_left h₁ hp.le
  apply le_trans _ (H.bmin one_pos)
  rw [mul_one, le_div_iff₀ (add_pos one_pos H.op)]
  apply le_of_mul_le_mul_left _ hd
  have he : R.δ = R.n + R.D := by unfold Frame.D;ring
  have h₆ := mul_lt_mul_of_pos_left h₃ (mul_pos hd (mul_pos hh H.b₀_pos))
  linarith only [h₄, h₅, h₆, congrArg (fun x => (R.K - R.o) * x) he]

theorem reserve_x (hx : 1 ≤ R.χ 1) :
    1 + R.H * R.b₀ / R.z * R.frac * (R.C + R.Ω) < R.M 1 := by
  have hh : 1 < (R.Y - 1) / (R.k - 1) :=
    (one_lt_div (sub_pos.mpr H.k1)).mpr (sub_lt_sub_right H.kY _)
  have hp := H.bpos one_pos
  have h₁ := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hp.le hx) H.Np.le
  have h₂ := mul_le_mul_of_nonneg_right (H.b₀_pay.trans h₁) H.Hp.le
  have h₃ := h₂.trans_lt (lt_mul_of_one_lt_right (lt_of_lt_of_le
    (mul_pos (mul_pos H.δp H.b₀_pos) H.Hp) h₂) hh)
  have h₄ := mul_lt_mul_of_pos_right h₃ (div_pos (sub_pos.mpr
    ((H.n1.trans H.nδ).trans H.dO)) (mul_pos H.Op H.zp))
  have he : R.M 1 - R.Y = R.N / R.O * (-R.line 1) := by
    rw [mul_neg, ← H.difference H.h1.ne' H.l1, one_mul, neg_sub]
  rw [H.atX] at he
  unfold Frame.frac Frame.C Frame.Ω
  simp only [div_eq_mul_inv, mul_inv_rev] at he h₄ ⊢
  linarith only [he, h₄, H.Y1]

end Valid

end
end SPR.N8.Tail33
