import SPR.N8.Exposure33.FirstBound

/-!
# Physical distance for a pair of large first roots
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem ρ_distance : 4 * B.ρ * B.π < (B.n - B.π) ^ 2 := by
  have he := H.distance_gap
  unfold Frame.gap at he
  linarith only [he, mul_pos H.ρp (sub_pos.mpr H.in'), sq_nonneg (B.n - 2 * B.i + B.π)]

theorem π_small {b : ℝ} (he : B.π ≤ B.s) (hl : 3 * B.s < 4 * b) (hu : b < B.π)
    (h : (B.n - B.π) ^ 2 ≤ B.π * (B.π - b)) :
    8 * B.z < B.n - B.π ∧ B.n - B.π ≤ 5 * B.s / 4 - b := by
  have hp := sub_pos.mpr (H.pi.trans H.in')
  have hs : 3 * B.π < 4 * b := by linarith only [hl, he]
  have hd : B.n - B.π < B.π / 2 := by
    by_contra! hh
    linarith only [mul_self_le_mul_self (half_pos H.πp).le hh, h,
      mul_lt_mul_of_pos_left hs H.πp]
  constructor
  · apply lt_of_mul_lt_mul_right _ H.πp.le
    linarith only [H.ρ_distance, mul_lt_mul_of_pos_left hd hp, mul_lt_mul_of_pos_right H.zρ H.πp]
  · by_contra! hh
    have hk : 0 < 5 * B.s / 4 - b := by linarith only [H.sp, hu, he]
    have ho : B.π * (B.π - b) ≤ B.s * (B.s - b) :=
      mul_le_mul he (sub_le_sub_right he _) (sub_pos.mpr hu).le H.sp.le
    linarith only [mul_self_lt_mul_self hk.le hh, h, ho, sq_nonneg (b - 3 * B.s / 4)]

private theorem dense_one {a b : ℝ} (he : B.π ≤ B.s)
    (hab : a ≤ b) (hu : b < B.π) (hl : 3 * B.s < 2 * (a + b))
    (hf : a * b = B.c * B.ξ) :
    B.π * (B.π - b) < (B.n - B.π) ^ 2 := by
  by_contra! h
  have ht : 3 * B.s < 4 * b := by linarith only [hl, hab]
  obtain ⟨h₁, h₂⟩ := H.π_small he ht hu h
  have hb : 0 < b := by linarith only [H.sp, ht]
  have h₃ : B.c * B.ξ < B.s * (9 / 8 * (B.n - B.π)) := by
    linarith only [H.distance, mul_lt_mul_of_pos_left h₁ H.sp,
      mul_le_mul_of_nonneg_right H.cs.le H.z0]
  have h₄ : 0 < 15 * B.s / 8 - b := by linarith only [hu, he, H.sp]
  linarith only [h₃, hf, mul_lt_mul_of_pos_right hl hb, mul_le_mul_of_nonneg_left h₂ H.sp.le,
    mul_pos (sub_pos.mpr ht) h₄]

theorem dense (he : B.π ≤ B.s) (hl : 3 * B.s < 2 * (B.c + B.ξ)) :
    B.π * (B.π - max B.c B.ξ) < (B.n - B.π) ^ 2 := by
  rcases le_total B.c B.ξ with h|h
  · rw [max_eq_right h]
    exact H.dense_one he h H.xp hl rfl
  · rw [max_eq_left h]
    exact H.dense_one he h H.cp (by linarith only [hl]) (mul_comm _ _)

end Valid

end
end SPR.N8.Data33
