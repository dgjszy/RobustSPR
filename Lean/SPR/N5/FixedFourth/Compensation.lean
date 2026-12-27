import SPR.N5.FixedFourth.Payments

/-!
# Compensating the change on the physical fourth corner

The leading weight is paid by the original odd lower edge. The shear
pays the remaining loss for every t between p and one.
-/

namespace SPR.N5.FixedFourth.Band

noncomputable section

variable (K : Band)

private theorem factor_bound :
    (1 - K.p * K.z) * K.factor ≤ K.τ * (2 * K.x - 1 - K.p) := by
  rcases le_total 1 (K.p * K.z) with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) K.factor_pos.le).trans
      (mul_nonneg K.wt.le (by linarith only [K.hx, K.pl]))
  have hy : (1 - K.p * K.z) * (K.Y * K.L) ≤ (1 - K.p) * (K.x - K.p) := by
    have h₁ : 1 - K.p * K.z ≤ (1 - K.p)^2 := by
      linarith only [mul_lt_mul_of_pos_left K.room K.hp,
        mul_lt_mul_of_pos_left K.hx K.hp]
    rw [K.YL]
    have h₂ := mul_le_mul_of_nonneg_right h₁ K.hy
    unfold y at h₂ ⊢
    linarith only [h₂, mul_le_mul_of_nonneg_left K.scale (sub_nonneg.mpr K.pl.le)]
  have hf : K.factor * K.L ≤ K.τ * (K.x * K.L + K.Y * K.L - (K.x - K.p)) := by
    rw [K.factor_eq]
    have h₁ := mul_le_mul_of_nonneg_left K.m_bound (mul_pos K.wt K.hl).le
    linarith only [h₁, congrArg (fun a : ℝ ↦ a * K.L) K.wt_eq]
  have h₁ : (1 - K.p * K.z) * (K.x * K.L + K.Y * K.L - (K.x - K.p)) ≤
      (2 * K.x - 1 - K.p) * K.L := by
    have h₂ : (1 - K.p * K.z) * K.x + K.p * (K.x - K.p) ≤ 2 * K.x - 1 - K.p := by
      have h₃ : 1 - K.p ≤ K.L := K.wv.le.trans (by linarith only [K.uz, K.hu])
      have h₄ : 1 - K.p ≤ K.x * (K.z - 1) := h₃.trans
        (by simpa only [one_mul] using! mul_le_mul_of_nonneg_right K.hx.le K.hl.le)
      linarith only [mul_le_mul_of_nonneg_left h₄ K.hp.le, K.hx]
    have h₃ := mul_le_mul_of_nonneg_right h₂ K.hl.le
    unfold L at hy h₃ ⊢
    linarith only [hy, h₃]
  apply le_of_mul_le_mul_right _ K.hl
  linarith only [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left h₁ K.wt.le]

/-- The factor multiplied by the width of the bottom root band. -/
theorem reserve : K.R₀ * K.w * (K.z - K.p) ≤ K.X := by
  have h₁ := K.factor_bound
  have h₂ := K.R₀_eq
  have h₃ := K.factor_eq
  unfold L at h₃
  unfold w X v L
  linarith only [h₁, h₃, h₂, congrArg (fun a : ℝ ↦ a * K.p) h₂]

theorem allowance : K.d * K.z ≤ K.J := by
  apply le_of_mul_le_mul_right _ K.hu
  have h₁ : K.u ≤ K.z := by unfold u; linarith only [K.xz]
  linarith only [K.d_fourth, mul_le_mul_of_nonneg_left h₁ (mul_nonneg K.hd K.z_pos.le),
    mul_nonneg K.hd (mul_pos K.hl K.hu).le]

theorem cost {t : ℝ} (hp : K.p ≤ t) (ht : t ≤ 1) :
    K.δ * (1 + (1 - t) / K.L) * ((t - K.p) * (K.z - t)) ≤
    t * K.τ * (K.J * ((t - K.p) * (K.z - t)) + (K.J * K.u - K.L * K.d * K.u) * (1 - t)) := by
  have hu := K.hp.trans_le hp
  have hz := sub_nonneg.mpr (ht.trans (K.hx.trans K.xz).le)
  have hw := sub_nonneg.mpr hp
  have hc : (t - K.p) * (K.z - t) ≤ t * K.z :=
    mul_le_mul (sub_le_self _ K.hp.le) (sub_le_self _ hu.le) hz hu.le
  have h₁ : K.δ * (1 + (1 - t) / K.L) ≤ K.τ * K.d * K.z := by
    have hl := K.hl
    have h₃ : K.L + (1 - t) ≤ K.z := by unfold L; linarith only [hu]
    unfold δ
    linarith only [mul_le_mul_of_nonneg_left h₃ (mul_nonneg K.wt.le K.hd),
      congrArg (fun a : ℝ ↦ a * (K.τ * K.d)) (div_mul_cancel₀ (1 - t) hl.ne')]
  have h₂ : K.d * K.z * ((t - K.p) * (K.z - t)) ≤
      t * (K.J * ((t - K.p) * (K.z - t)) + (K.J * K.u - K.L * K.d * K.u) * (1 - t)) := by
    have hl := sub_nonneg.mpr ht
    linarith only [mul_le_mul_of_nonneg_right K.allowance
      (mul_nonneg hu.le (mul_nonneg hw hz)), mul_le_mul_of_nonneg_right K.d_fourth
        (mul_nonneg hu.le hl), mul_le_mul_of_nonneg_right hc
          (mul_nonneg (mul_nonneg K.hd K.z_pos.le) hl)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hw hz),
    mul_le_mul_of_nonneg_left h₂ K.wt.le]

end
end SPR.N5.FixedFourth.Band
