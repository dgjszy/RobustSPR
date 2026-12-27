import SPR.N8.Tail33.Floor

/-!
# The lower odd amplitude in the seventh observation
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem ym : 0 < R.y + R.m - R.s := by linarith only [H.sm, H.yp]
theorem nm : 0 < R.n + R.m - R.s := by linarith only [H.sm, H.np]
theorem mK : R.m < R.K := sub_lt_sub H.k1 H.Av

theorem b_seventh :
    (R.n + R.s) / R.δ * (R.y / (R.y + R.K - R.s)) < R.b R.y := by
  have hy := H.yp
  have hs := H.sK.trans H.jump
  have h₁ : R.y + R.o < R.y + R.K - R.s := by linarith only [hs]
  have h₂ : (R.n + R.s) / R.δ < (R.n + (R.K - R.o)) / R.N :=
    div_lt_div₀ (add_lt_add_right hs _) H.Nd.le (by linarith only [H.np, H.sp, hs]) H.Np
  have hp := div_pos hy (add_pos hy H.op)
  have h₃ := div_lt_div_of_pos_left hy (add_pos hy H.op) h₁
  have h₄ := mul_lt_mul_of_pos h₂ h₃ (div_pos (add_pos H.np H.sp) H.δp) hp
  apply h₄.trans_le
  apply le_of_mul_le_mul_left _ H.Np
  rw [← mul_assoc, mul_div_cancel₀ _ H.Np.ne', ← mul_div_assoc]
  exact H.bmin hy

theorem odd_shift :
    R.y / (R.y + R.m - R.s) * ((R.y - 1 + R.m) / (R.y - 1)) <
    R.y / (R.y + R.K - R.s) * ((R.y - R.A) / (R.y - R.k)) := by
  have ha : 0 < R.y + R.K - R.s := by linarith only [H.ym, H.mK]
  have hy := sub_pos.mpr H.y1
  have hv := H.yp
  have hb := H.ym
  have h₁ : (R.y - 1 + R.K) / (R.y - 1) < (R.y - R.A) / (R.y - R.k) := by
    rw [div_lt_div_iff₀ hy (sub_pos.mpr H.ky)]
    have hs := mul_pos H.Kp (sub_pos.mpr H.k1)
    unfold Frame.K at hs ⊢
    linarith only [hs]
  apply lt_trans _ (mul_lt_mul_of_pos_left h₁ (div_pos hv ha))
  field_simp
  linarith only [mul_pos (sub_pos.mpr H.mK) (sub_pos.mpr (H.sm.trans H.m1))]

theorem seventh_gain :
    (R.n + R.s) / R.δ * (R.y / (R.y + R.m - R.s)) * ((R.y - 1 + R.m) / (R.y - 1)) <
      R.b R.y * ((R.y - R.A) / (R.y - R.k)) := by
  rw [mul_assoc]
  apply (mul_lt_mul_of_pos_left H.odd_shift (div_pos (add_pos H.np H.sp) H.δp)).trans
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right H.b_seventh
    (div_pos (sub_pos.mpr H.Ay) (sub_pos.mpr H.ky))

end Valid

end
end SPR.N8.Tail33
