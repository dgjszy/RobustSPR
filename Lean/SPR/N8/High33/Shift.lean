import SPR.N8.High33.Frame

/-!
# Bounds on the displacement of the first two odd roots
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem displacement_D : R.o ≤ R.D * (R.z + R.H) := by
  have h₁ : R.K - R.o < R.D := by
    have hh := H.odd.trans (mul_le_of_le_one_left H.Np.le H.θ1)
    unfold Frame.D
    linarith only [hh, H.Nd]
  apply le_trans ((le_mul_of_one_le_right H.op.le H.k1.le).trans H.shift)
  exact mul_le_mul h₁.le (by unfold Frame.z Frame.H;linarith only [H.iA])
    (sub_pos.mpr H.An).le H.Dp.le

theorem displacement_half : R.o ≤ (1 / 2) * (R.z + R.H) := by
  have ha := H.spread
  have hz : R.K < R.n - R.A := sub_lt_sub_right H.kn _
  have hp := mul_lt_mul_of_pos_right (sub_lt_self R.n H.Ap) H.op
  have hk := mul_lt_mul_of_pos_right hz H.op
  have ht : 2 * R.o ≤ R.n - R.A := by
    apply le_of_mul_le_mul_right _ H.Kp
    linarith only [ha, hp, hk]
  unfold Frame.H Frame.z
  linarith only [H.iA, ht]

theorem displacement : R.o ≤ (R.z + R.H) * min R.D (1 / 2) := by
  rw [mul_min_of_nonneg _ _ (add_pos H.zp H.Hp).le, mul_comm, mul_comm _ (1 / 2:ℝ)]
  exact le_min H.displacement_D H.displacement_half

theorem M₁_bound {M : ℝ} (he : R.H + R.B < R.β) (h : R.β * (M - R.o) ≤ R.T) :
    M ≤ R.M₁ := by
  have h₁ := h.trans (H.T_max.trans (mul_le_mul_of_nonneg_right he.le H.kp'.le))
  have h₂ := le_of_mul_le_mul_left h₁ H.βp
  unfold Frame.M₁
  linarith only [h₂, H.displacement]

end Valid

end
end SPR.N8.Tail33
