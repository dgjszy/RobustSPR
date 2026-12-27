import SPR.N8.Constant33.Single

/-!
# The two positive prices in the constant case
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

variable (h : R.Level)

include h

theorem single_v : R.single R.v < R.O := by
  have h₀ : 1 < (R.v - R.i) / (R.v - R.A) :=
    (one_lt_div (sub_pos.mpr H.Av)).mpr (sub_lt_sub_left H.iA _)
  have h₁ : 1 < R.amp R.v * ((R.v - R.i) / (R.v - R.A)) :=
    h₀.trans_le (le_mul_of_one_le_left (one_pos.trans h₀).le h.v)
  have h₂ : R.O / R.N < (R.O - R.v) / (R.N - R.v) := by
    rw [div_lt_div_iff₀ H.Np (sub_pos.mpr H.vN)]
    linarith only [mul_pos H.vp (sub_pos.mpr (H.Nd.trans H.dO))]
  have h₃ : (R.Y - R.v) * (R.O / R.N) < R.F R.v := by
    rw [H.Fv]
    exact mul_lt_mul_of_pos
      (lt_mul_of_one_lt_left (sub_pos.mpr H.vY) h₁) h₂ (sub_pos.mpr H.vY)
      (div_pos (sub_pos.mpr H.vO) (sub_pos.mpr H.vN))
  have h₄ := mul_lt_mul_of_pos_left h₃ H.Np
  rw [← H.single_eq H.vl H.vh.ne', mul_left_comm, mul_div_cancel₀ _ H.Np.ne'] at h₄
  apply lt_of_mul_lt_mul_left _ H.vp.le
  linarith only [h₄]

theorem single_x : R.O + R.m * R.Ξ < R.single 1 := by
  have h₁ := H.scaled_x one_pos (show 1 * (R.q - R.A) / (R.q - R.i) ≤ R.amp 1 by
    rw [one_mul]
    exact ((div_lt_one (sub_pos.mpr H.iq)).mpr (sub_lt_sub_left H.iA _)).le.trans h.x)
  rw [← H.Fx, one_mul] at h₁
  have h₂ := mul_lt_mul_of_pos_left h₁ H.Np
  rw [mul_neg, ← H.single_eq H.l1 H.h1.ne', one_mul] at h₂
  have h₃ := mul_lt_mul_of_pos_left H.unit_pay (div_pos (sub_pos.mpr H.O1) H.zp)
  have he : (R.O - 1) / R.z * (R.z * (R.k - 1)) = (R.O - 1) * (R.k - 1) := by
    have hz := H.zp
    field_simp
  rw [mul_add, he] at h₃
  unfold Frame.Ξ
  linarith only [h₂, h₃, mul_pos H.Op (sub_pos.mpr H.kY), H.k1]

end Valid

end
end SPR.N8.Tail33
