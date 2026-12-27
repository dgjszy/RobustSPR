import SPR.N5.Saturation.Window
import SPR.N5.Saturation.Half
import SPR.N5.Saturation.Gap

/-!
# The low coefficient budget

The affine comparison separates the base price from the interpolation
deficit. This makes the two possible orders of A and a explicit.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

variable {k : ℝ}

theorem Window.pos {K : Frame} (hk : K.Window k) : 0 < k :=
  by linarith only [hk.twice, K.zp]

theorem Window.above {K : Frame} (hk : K.Window k) : K.z < k :=
  by linarith only [hk.twice, K.zp]

private theorem mix (ha : 0 < K.gapA) :
    K.z ≤ K.X * K.weight + K.τ * (K.L * K.D / K.z) := by
  have h₁ := mul_le_mul_of_nonneg_left K.weight_zero (sub_nonneg.mpr K.half)
  have h₂ := mul_le_mul_of_nonneg_left (K.weight_half ha) K.wt.le
  unfold X
  linarith only [h₁, h₂, congrArg (fun r : ℝ ↦ r * K.τ * K.weight) K.uv]

private theorem simple_mix (ha : K.gapA ≤ 0) :
    K.z * (K.A - K.τ * K.a) ≤ K.A * K.X * K.weight := by
  have hx : (1 - K.τ) * K.L ≤ K.X := by
    unfold X
    linarith only [mul_le_mul_of_nonneg_left (show K.v ≤ K.L by
      linarith only [K.uv, K.hu]) K.wt.le]
  have h₁ := mul_le_mul_of_nonneg_left K.weight_zero
    (mul_nonneg K.Ap.le (show 0 ≤ 1 - K.τ by linarith only [K.half]))
  have h₂ := mul_le_mul_of_nonneg_right hx (mul_pos K.Ap K.weight_pos).le
  unfold gapA at ha
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left ha (mul_pos K.zp K.wt).le]

private theorem limited_mix (ha : 0 < K.gapA) :
    K.z * (K.A - K.τ * K.a) ≤ K.A * K.X * K.weight + K.τ * K.gapA * (K.L * K.D / K.z) := by
  have h₁ : K.L * K.D / K.z ≤ K.z := by
    rw [div_le_iff₀ K.zp]
    exact mul_le_mul (sub_le_self _ zero_le_one) (sub_le_self _ K.hp.le) K.hD.le K.zp.le
  have h₂ := mul_le_mul_of_nonneg_left (K.mix ha) K.Ap.le
  unfold gapA
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (mul_pos K.wt K.a_pos).le]

theorem base_bound (hk : K.Window k) :
    k * K.D * K.R₀ ≤ k * K.A * K.X * K.weight + K.D * K.gainSum * K.L := by
  have h₀ := congrArg (fun r : ℝ ↦ k * r) K.R₀_eq
  rcases le_or_gt K.gapA 0 with ha | ha
  · linarith only [h₀, mul_le_mul_of_nonneg_left (K.simple_mix ha) hk.pos.le,
      mul_pos (mul_pos K.hD K.sum_pos) K.hL]
  have hp := div_pos (mul_pos K.hL K.hD) K.zp
  have h₁ := mul_le_mul_of_nonneg_right hk.small hp.le
  have h₂ := congrArg (fun r : ℝ ↦ K.gainSum * r) (div_mul_cancel₀ (K.L * K.D) K.zp.ne')
  linarith only [h₀, h₁, h₂, mul_le_mul_of_nonneg_left (K.limited_mix ha) hk.pos.le]

theorem lower_odd : K.τ * K.b * (K.q - 1) = K.X + K.u * (K.τ * K.A * K.J - K.δ) := by
  have h₁ := K.matched
  unfold X
  have hm := K.m_eq
  rw [show K.x = K.u + 1 by unfold u; ring] at hm
  unfold j at h₁
  linarith only [h₁, congrArg (fun r : ℝ ↦ K.τ * r) hm]

theorem lower_X : K.X ≤ K.τ * K.b * (K.q - 1) := by
  rw [K.lower_odd]
  exact le_add_of_nonneg_right (mul_nonneg K.hu.le (sub_nonneg.mpr K.credit_scaled))

theorem face (hk : K.Window k) :
    K.w * K.D * (k * (K.R + K.δ) - K.gainSum * K.L) ≤
      k * K.A * (K.τ * K.b * (K.q - 1) + K.w * K.X / K.x) := by
  have h₁ : K.w * K.weight = 1 + K.w / K.x := by
    have hp := K.hw
    have hx := K.xp
    unfold weight
    field_simp
  have h₂ := mul_le_mul_of_nonneg_left (K.base_bound hk) K.hw.le
  have h₃ := congrArg (fun t : ℝ ↦ k * K.A * K.X * t) h₁
  have h₄ := mul_le_mul_of_nonneg_left K.correction (mul_pos hk.pos K.wt).le
  have h₅ := mul_le_mul_of_nonneg_right K.hw1 (mul_nonneg
    (mul_pos (mul_pos hk.pos K.wt) (mul_pos K.zp K.hD)).le K.hd)
  rw [K.lower_odd, R, δ]
  rw [show K.z = K.L + 1 by unfold L; ring] at h₄ h₅
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₂, h₃, h₄, h₅]

end
end SPR.N5.FixedFirst.Frame
