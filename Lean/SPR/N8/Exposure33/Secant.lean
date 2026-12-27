import SPR.N8.Exposure33.Model

/-!
# Bounding the relative rise of the early factor
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem U_delta {u t : ℝ} (hu : B.s < u) (h : u ≤ t) :
    B.U t / B.U u - 1 = (t - u) / ((u - B.s) * ((t - B.c) * (t - B.ξ) * (u - B.r)))*
      ((B.s - B.c) * (B.s - B.ξ) * (t + u - B.s - B.r) - B.M * (t - B.s) * (u - B.s)) := by
  have h₁ := sub_pos.mpr (H.rs.trans hu)
  have h₂ := sub_pos.mpr hu
  have h₃ := sub_pos.mpr (H.xs.trans hu)
  have h₄ := sub_pos.mpr (H.cs.trans hu)
  have h₅ := sub_pos.mpr ((H.xs.trans hu).trans_le h)
  have h₆ := sub_pos.mpr ((H.cs.trans hu).trans_le h)
  unfold Frame.U Frame.M
  field_simp
  ring

theorem U_numer {u t : ℝ} (hu : B.s < u) (h : u ≤ t) :
    (B.s - B.c) * (B.s - B.ξ) * (t + u - B.s - B.r) - B.M * (t - B.s) * (u - B.s) ≤
      B.M * B.g₀ * (t + u - B.s) := by
  have hh := H.cross_i.trans H.iA
  rw [Frame.cross, ← lt_sub_iff_add_lt', div_lt_iff₀ H.Mpos] at hh
  have h₁ : 0 < t + u - B.s := by linarith only [hu, h, H.sp]
  have h₂ := mul_pos H.rp (mul_pos (sub_pos.mpr H.cs) (sub_pos.mpr H.xs))
  unfold Frame.g₀
  linarith only [h₂, mul_lt_mul_of_pos_right hh h₁,
    mul_pos H.Mpos (mul_pos (sub_pos.mpr (hu.trans_le h)) (sub_pos.mpr hu))]

theorem U_denom (hl : 2 * (B.c + B.ξ) ≤ 3 * B.s) {u t : ℝ} (hu : B.s < u) (h : u ≤ t) :
    B.M * (u * t * (t - B.s)) ≤ B.s * ((t - B.c) * (t - B.ξ) * (u - B.r)) := by
  have ht := hu.trans_le h
  have h₁ : 2 * B.M * u ≤ B.s * (u - B.r) := by
    unfold Frame.M
    linarith only [mul_le_mul_of_nonneg_right hl (H.sp.trans hu).le,
      mul_pos H.rp (sub_pos.mpr hu), mul_pos H.rp (H.sp.trans hu)]
  have h₂ : t * (t - B.s) ≤ 2 * ((t - B.c) * (t - B.ξ)) := by
    linarith only [mul_le_mul_of_nonneg_right hl (sub_pos.mpr ht).le,
      sq_nonneg (t - B.s), mul_pos (sub_pos.mpr H.cs) (sub_pos.mpr H.xs)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_pos (H.sp.trans ht) (sub_pos.mpr ht)).le,
    mul_le_mul_of_nonneg_right h₂ (mul_pos H.sp (sub_pos.mpr (H.rs.trans hu))).le]

end Valid

end
end SPR.N8.Data33
