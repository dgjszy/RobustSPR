import SPR.N5.FixedFirst.Contacts
import SPR.N5.FixedFirst.LowPrices

/-!
# The physical low corner with the odd constant fixed

Expanding the sheared lower edge leaves J * t * w * L. This term pays for the
correction without an upper bound on the even or odd gain.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

private theorem low_odd (fix : K.q = K.B * K.c * K.z) {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ 1) :
    K.z * (K.x - t) * (1 - t) + K.J * t * K.w * K.L ≤ K.O t - K.J * K.F t := by
  have h₁ := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hl)) (sub_nonneg.mpr K.b_le)
  have h₂ := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hl)) K.hL.le
  unfold O F w L
  rw [fix, ← mul_assoc K.b, ← mul_assoc K.b, K.b_eq]
  unfold L at h₂
  linear_combination h₁ + h₂ - (1 - t) * K.z * K.line

private theorem odd_credit (fix : K.q = K.B * K.c * K.z) {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ 1) :
    K.z * (K.x - t) * ((1 - t) * (1 - t + K.τ * K.u) + K.τ * K.w * K.β * t) ≤
      (K.h - t) * (K.O t - K.J * K.F t) := by
  have h₁ := mul_le_mul_of_nonneg_left (K.low_odd fix ht hl)
    (sub_nonneg.mpr (hl.trans K.middle.1.le))
  have h₂ : K.τ * (K.x - t) ≤ K.h - t := by
    have hv := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr
      (show K.τ ≤ 1 by linarith only [K.half]))
    unfold h u
    linarith only [hv]
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (mul_nonneg (mul_nonneg K.gain ht) K.hw.le) K.hL.le)
  have h₄ := mul_le_mul_of_nonneg_right (K.beta_shear fix) (mul_nonneg
    (mul_pos K.wt (sub_pos.mpr (hl.trans_lt K.hx))).le (mul_nonneg ht K.hw.le))
  unfold h at h₁ h₃ ⊢
  linarith only [h₁, h₃, h₄]

private theorem even_cost {t : ℝ} (ht : K.p ≤ t) (hl : t ≤ 1) :
    K.D * K.P t ≤ K.z * K.A * (K.x - t) * (K.α * (1 - t) + K.τ * K.β - K.k * t) := by
  have hx := sub_pos.mpr (hl.trans_lt K.hx)
  have h₀ := K.hp.trans_le ht
  have h₁ : K.R₀ * K.D = K.z * K.α * K.A := by rw [K.R₀_eq, mul_assoc, K.alpha_eq]
  have h₂ : K.D * K.X ≥ K.k * K.z * K.A * (K.x - t) := by
    have h : K.x - t ≤ K.C := sub_le_sub_left ht _
    linarith only [K.k_eq, mul_le_mul_of_nonneg_left h
      (mul_pos (mul_pos K.kp K.zp) K.Ap).le]
  have h₃ : K.P t = (K.R₀ * (1 - t) + K.τ * K.d * (K.z - t)) * (K.x - t) - t * (K.X + (1 - t)) := by
    unfold P R δ X v L
    ring
  rw [h₃]
  linarith only [congrArg (fun r : ℝ ↦ r * (1 - t) * (K.x - t)) h₁,
    mul_le_mul_of_nonneg_left h₂ h₀.le, mul_nonneg (mul_pos K.hD h₀).le (sub_nonneg.mpr hl),
    congrArg (fun r : ℝ ↦ K.τ * K.z * (K.x - t) * r) K.beta_eq,
    mul_nonneg (mul_pos (mul_pos K.wt K.hD) (mul_pos h₀ hx)).le K.hd]

/-- The last physical corner is needed only when the even numerator is positive. -/
theorem bottomCorner (fix : K.q = K.B * K.c * K.z)
    {t : ℝ} (ht : K.p ≤ t) (hl : t ≤ 1) (hp : 0 ≤ K.P t) :
    0 ≤ K.P t * K.F t + K.A * t * (K.h - t) * (K.O t - K.J * K.F t) := by
  have h₀ := K.hp.trans_le ht
  have h₁ : (t - K.p) * (K.z - t) ≤ K.w * t * K.D := by
    have hh : t - K.p ≤ K.w * t := by
      unfold w
      linarith only [mul_le_mul_of_nonneg_left hl K.hp.le]
    exact mul_le_mul hh (sub_le_sub_left ht _)
      (sub_nonneg.mpr (hl.trans (K.hx.trans K.xz).le)) (mul_pos K.hw h₀).le
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp
  have h₃ := mul_le_mul_of_nonneg_left (K.even_cost ht hl) (mul_pos K.hw h₀).le
  have h₄ := mul_le_mul_of_nonneg_left (K.odd_credit fix h₀.le hl) (mul_pos K.Ap h₀).le
  have h₅ := mul_nonneg (mul_pos (mul_pos K.Ap h₀)
    (mul_pos K.zp (sub_pos.mpr (hl.trans_lt K.hx)))).le (K.scalar h₀.le hl)
  unfold debt at h₅
  unfold F at h₄ ⊢
  linarith only [h₂, h₃, h₄, h₅]

end
end SPR.N5.FixedFirst.Frame
