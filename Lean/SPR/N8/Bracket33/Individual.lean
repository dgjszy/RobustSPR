import SPR.N8.Bracket33.Trial

/-!
# Three price comparisons for a common scaled function
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem iq : R.i < R.q := H.i1.trans H.q1

theorem scaled_v {a x : ℝ} (ha : 0 < a) (hx : a * (R.q - R.A) / (R.q - R.i) ≤ x) :
    a * (R.Y - R.v) < x * ((R.v - R.i) / (R.v - R.A)) *
      (R.Y - R.v) * ((R.O - R.v) / (R.N - R.v)) := by
  have h₁ : (R.q - R.i) / (R.q - R.A) < (R.v - R.i) / (R.v - R.A) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr H.Aq) (sub_pos.mpr H.Av)]
    linarith only [mul_pos (sub_pos.mpr H.iA) (sub_pos.mpr (H.v1.trans H.q1))]
  have h₂ : a < x * ((R.v - R.i) / (R.v - R.A)) := by
    have h := sub_pos.mpr H.Aq
    have hi := sub_pos.mpr H.iq
    have hp := div_pos (mul_pos ha h) hi
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left h₁ hp |>.trans_le
      (mul_le_mul_of_nonneg_right hx (div_pos (sub_pos.mpr H.iv) (sub_pos.mpr H.Av)).le))
    field_simp
  have h₃ := mul_lt_mul_of_pos_right h₂ (sub_pos.mpr H.vY)
  exact h₃.trans (lt_mul_of_one_lt_right ((mul_pos ha (sub_pos.mpr H.vY)).trans h₃)
    ((one_lt_div (sub_pos.mpr H.vN)).mpr (sub_lt_sub_right (H.Nd.trans H.dO) _)))

theorem scaled_x {a x : ℝ} (ha : 0 < a) (hx : a * (R.q - R.A) / (R.q - R.i) ≤ x) :
    a * ((1 - R.A) * R.b 1 * ((R.O - 1) / R.z)) <
      x * R.b 1 * R.H * ((R.Y - 1) / (R.k - 1)) * ((R.O - 1) / R.z) := by
  have h₁ : a * (1 - R.A) < x * R.H := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hx H.Hp.le)
    have hi := sub_pos.mpr H.iq
    unfold Frame.H
    field_simp
    linarith only [mul_pos (sub_pos.mpr H.iA) (sub_pos.mpr H.q1)]
  have h₂ := mul_lt_mul_of_pos_right h₁ (H.bpos one_pos)
  have h₃ : 1 < (R.Y - 1) / (R.k - 1) :=
    (one_lt_div (sub_pos.mpr H.k1)).mpr (sub_lt_sub_right H.kY _)
  have hp := mul_pos (mul_pos ha (sub_pos.mpr H.A1)) (H.bpos one_pos)
  have ht := h₂.trans (lt_mul_of_one_lt_right (hp.trans h₂) h₃)
  convert mul_lt_mul_of_pos_right ht (div_pos (sub_pos.mpr H.O1) H.zp) using 1 <;> ring

theorem scaled_y {x : ℝ} (hx : 1 ≤ x) :
    R.priceY * (R.p - R.y) <
      x * R.b R.y * ((R.y - R.A) / (R.y - R.k)) * ((R.y - R.γ) / (R.y - R.n)) * (R.δ - R.y) := by
  have h : 1 < (R.y - R.γ) / (R.y - R.n) :=
    (one_lt_div (sub_pos.mpr H.ny)).mpr (sub_lt_sub_left H.gn _)
  have h₁ := h.trans_le (le_mul_of_one_le_left (one_pos.trans h).le hx)
  have h₂ := lt_mul_of_one_lt_left (mul_pos H.priceY_pos (sub_pos.mpr H.yp')) h₁
  rw [Frame.priceY, mul_assoc _ (_ / _) (R.p - R.y),
    div_mul_cancel₀ _ (sub_pos.mpr H.yp').ne'] at h₂
  unfold Frame.priceY
  rw [mul_assoc _ (_ / (R.p - R.y)) (R.p - R.y), div_mul_cancel₀ _ (sub_pos.mpr H.yp').ne']
  convert h₂ using 1
  ring

end Valid

end
end SPR.N8.Tail33
