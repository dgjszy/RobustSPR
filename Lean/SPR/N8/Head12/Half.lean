import SPR.N8.Head12.Second

/-!
# The two early readings force a strict half bound
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem right_half (hc : R.i + R.r ≤ 2 * R.c) : R.r * (2 - R.q) < R.q * (1 - R.q) := by
  have h := H.p1.trans H.pPa
  rw [Frame.Pa, one_lt_div (sub_pos.mpr H.qc)] at h
  have h₁ := h.trans (mul_lt_mul_of_pos_left (sub_lt_sub_right H.Si R.q)
    (mul_pos H.u1' H.q1'))
  have h₂ := mul_lt_mul_of_pos_left h₁ H.qp
  rw [← mul_assoc, ← mul_assoc, mul_sub R.q 1, mul_one, mul_comm R.q R.u, H.u_eq] at h₂
  have h₃ : 1 < R.i - R.q := by unfold Frame.i;linarith only [H.qd]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr H.qi).le
  linarith only [h₂, mul_le_mul_of_nonneg_left hc H.qp.le,
    mul_pos (mul_pos H.qp (sub_pos.mpr H.rq)) (sub_pos.mpr h₃)]

theorem left_half (hc : R.i + R.r ≤ 2 * R.c) :
    R.d * R.i < R.r * (2 + 3 * R.d + 2 * R.d ^ 2) := by
  have h := H.p1.trans H.pPs
  rw [Frame.Ps, one_lt_div (mul_pos H.dp H.cp)] at h
  have h₁ := h.trans (mul_lt_mul_of_pos_left H.Si (mul_pos H.rp H.ip))
  have h₂ := mul_le_mul_of_nonneg_left hc H.dp.le
  unfold Frame.i at h₁ h₂ ⊢
  linarith only [h₁, h₂]

theorem half_gap :
    R.q * (1 - R.q) * (2 + 3 * R.d + 2 * R.d ^ 2) < R.d * R.i * (2 - R.q) := by
  have hd := H.dp
  have hq := H.qp
  have hv : 0 < (2 * (1 - R.q) ^ 2 + R.q ^ 2) + (R.d + R.q) * (2 * (1 - R.q) ^ 2 + R.q) := by
    positivity
  unfold Frame.i
  linarith only [mul_pos (sub_pos.mpr H.qd) hv, pow_pos H.qp 4]

theorem g_half : 2 * R.g < 1 := by
  by_contra! h
  have hc : R.i + R.r ≤ 2 * R.c := by
    have h₁ := mul_le_mul_of_nonneg_right h (sub_pos.mpr H.ri).le
    rw [mul_assoc, H.g_eq] at h₁
    linarith only [h₁]
  have hd := H.dp
  have h₁ := mul_lt_mul_of_pos_right (H.left_half hc) (show 0 < 2 - R.q by linarith [H.q1])
  have h₂ := mul_lt_mul_of_pos_right (H.right_half hc)
    (show 0 < 2 + 3 * R.d + 2 * R.d ^ 2 by positivity)
  linarith only [h₁, h₂, H.half_gap]

theorem split_S : R.S - R.t < R.i - R.S := by
  unfold Frame.S Frame.i Frame.t
  linarith only [mul_pos H.e1' (sub_pos.mpr H.g_half)]

end Valid

end
end SPR.N8.Head12
