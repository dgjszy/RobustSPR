import SPR.N5.FixedFirst.Shape
import SPR.N5.FixedFirst.Endpoint

/-!
# Terminal quotient on the full interpolation interval

With a correction, the large gap pays the whole deficit. With no
correction, interpolate the two separate inequalities for the near
and far zones. No square roots of parameters are required.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

/-- A large middle gap absorbs the entire terminal deficit. -/
theorem strong (hg : 0 < K.G) : K.Δ ≤ K.f := by
  have h₁ : (K.p * K.z - K.x) * K.a ≤ 2 * K.A * K.x := by
    have h := mul_le_mul_of_nonneg_right K.prod K.a_pos.le
    linarith only [h, mul_pos K.xp K.a_pos,
      mul_lt_mul_of_pos_left K.a_lt (mul_pos K.Ap K.xp)]
  have h₂ : K.x ≤ 2 * K.C := by
    have h := K.active hg
    unfold C
    unfold u at h
    linarith only [K.pl, h]
  have h₃ : (K.p * K.z - K.x) * K.a + K.C * K.d * K.D ≤ K.A * K.C * K.u := by
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ K.Ap.le,
      mul_le_mul_of_nonneg_left (K.beta_active hg) (mul_pos K.Ap K.hC).le,
      congrArg (fun t ↦ t * K.C) K.beta_eq]
  rw [K.f_eq]
  unfold Δ
  linarith only [K.base, mul_le_mul_of_nonneg_left h₃ K.wt.le]

private theorem near_zero (hd : K.d = 0) : K.Δ ≤ 2 * K.f := by
  have h₁ := mul_nonneg (mul_nonneg K.hL.le (sub_nonneg.mpr K.half))
    (show 0 ≤ 2 * K.A * K.C * K.w - (K.r - K.e * K.p^2) by
      linarith only [K.base, mul_pos (mul_pos K.Ap K.hC) K.hw])
  have h₂ := mul_le_mul_of_nonneg_left K.half_near K.wt.le
  apply le_of_mul_le_mul_right _ K.hL
  rw [K.f_eq, Δ, hd]
  unfold halfΔ halfF at h₂
  linarith only [h₁, h₂, congrArg (fun t ↦ K.τ * (K.p * K.z - K.x) * t) K.a_eq]

private theorem far_zero (hd : K.d = 0) : K.Δ ≤ K.f + K.p * (K.D * K.T) := by
  have h₁ := mul_nonneg (mul_nonneg K.hL.le (sub_nonneg.mpr K.half))
    (show 0 ≤ K.A * K.C * K.w + K.p * (K.z + K.e * K.p) - (K.r - K.e * K.p^2) by
      linarith only [K.base, mul_pos K.hp (add_pos_of_pos_of_nonneg K.zp
        (mul_nonneg K.he K.hp.le))])
  have h₂ := mul_le_mul_of_nonneg_left K.half_far K.wt.le
  apply le_of_mul_le_mul_right _ K.hL
  rw [K.f_eq, K.T_eq, Δ, hd]
  unfold halfΔ halfF halfT at h₂
  linarith only [h₁, h₂, congrArg (fun t ↦ K.τ * (2 * K.p * K.z - K.x) * t) K.a_eq]

theorem estimates : K.Δ ≤ 2 * K.f ∧ K.Δ ≤ K.f + K.p * (K.D * K.T) := by
  rcases le_or_gt K.G 0 with hg | hg
  · exact ⟨K.near_zero (K.d_zero hg), K.far_zero (K.d_zero hg)⟩
  · exact ⟨by linarith only [K.strong hg, K.f_pos],
      (K.strong hg).trans (le_add_of_nonneg_right (mul_pos K.hp (mul_pos K.hD K.T_pos)).le)⟩

theorem bound_low : 0 ≤ K.p * (K.D * K.T) + K.Δ := by
  apply nonneg_of_mul_nonneg_right _ K.zp
  linarith only [K.delta_eq,
    mul_pos (mul_pos K.hD K.xp) (add_pos_of_pos_of_nonneg K.R_pos K.dh)]

/-- Three explicit zones for the quadratic quotient at the largest contact. -/
theorem terminal {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K.D * K.T * (t - K.p)^2 + K.f * t - K.Δ * (t - K.p) := by
  have h₁ := mul_pos K.hD K.T_pos
  have h₂ := mul_nonneg h₁.le (sq_nonneg (t - K.p))
  rcases le_total t K.p with hl | hl
  · apply nonneg_of_mul_nonneg_right _ K.hp
    linarith only [mul_nonneg K.bound_low (sq_nonneg (t - K.p)),
      mul_nonneg K.delta_min (mul_nonneg ht (sub_nonneg.mpr hl)),
      mul_nonneg K.f_pos.le (sq_nonneg t)]
  rcases le_total t (2 * K.p) with hr | hr
  · linarith only [h₂, mul_le_mul_of_nonneg_right K.estimates.1 (sub_nonneg.mpr hl),
      mul_nonneg K.f_pos.le (sub_nonneg.mpr hr)]
  · linarith only [mul_le_mul_of_nonneg_right K.estimates.2 (sub_nonneg.mpr hl),
      mul_pos K.f_pos K.hp, mul_nonneg h₁.le
        (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))]

end
end SPR.N5.FixedFirst.Frame
