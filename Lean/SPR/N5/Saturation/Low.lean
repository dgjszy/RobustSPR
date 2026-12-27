import SPR.N5.Saturation.High

/-!
# Low - frequency estimates in the physical coordinates

The coefficient interval for the odd constant can have arbitrary width.
The upper and lower bounds use the same odd root and the same scale.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

variable {k t : ℝ}

private theorem odd_weight (ht : 0 ≤ t) (hl : t ≤ 1) :
    (K.τ * K.b * (K.q - 1) + K.w * K.X / K.x * (1 - t)) * (K.x - t) ≤
      (K.h - t) * K.b * (K.q - t) := by
  have h₀ := (show 1 ≤ K.q from
    K.hx.le.trans (K.xz.le.trans K.q_large))
  have h₁ : K.w * K.X / K.x * (K.x - t) ≤ K.X := by
    rw [div_mul_eq_mul_div, div_le_iff₀ K.xp]
    have ha := mul_le_mul_of_nonneg_right K.hw1 K.X_pos.le
    linarith only [mul_le_mul_of_nonneg_right ha K.xp.le,
      mul_nonneg (mul_pos K.hw K.X_pos).le ht]
  have h₂ : K.X ≤ (1 - K.τ) * K.b * (K.q - 1) := by
    linarith only [K.lower_X, mul_le_mul_of_nonneg_right K.half
      (mul_nonneg K.bp.le (sub_nonneg.mpr h₀))]
  have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) (sub_nonneg.mpr hl)
  have h₄ := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hl.trans K.middle.1.le)) K.bp.le)
    (sub_nonneg.mpr hl)
  unfold h u at h₄ ⊢
  linarith only [h₃, h₄]

private theorem taper (ht : K.p ≤ t) (hl : t ≤ 1) :
    K.A * (K.w * K.X / K.x) * (1 - t) * (K.x - t) ≤ K.w * K.D * K.X := by
  have h₀ := K.hp.le.trans ht
  have h₁ : (1 - t) * (K.x - t) ≤ K.C := by
    calc
      _ ≤ K.x - t := mul_le_of_le_one_left (sub_nonneg.mpr (hl.trans K.hx.le))
          (sub_le_self _ h₀)
      _ ≤ _ := sub_le_sub_left ht K.x
  have h₂ : K.A * ((1 - t) * (K.x - t)) ≤ K.D * K.x := by
    linarith only [mul_le_mul_of_nonneg_left h₁ K.Ap.le, K.D_lower, mul_pos K.Ap K.hw,
      mul_le_mul_of_nonneg_left K.hx.le K.hD.le]
  have hx := K.xp
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_pos K.hw K.X_pos).le]

private theorem odd_bound (ht : K.p ≤ t) (hl : t ≤ 1) :
    K.A * (K.τ * K.b * (K.q - 1) + K.w * K.X / K.x) * (1 - t) * (K.x - t) - K.w * K.D * t * K.X ≤
      K.A * (K.h - t) * K.b * (K.q - t) * (1 - t) := by
  have h₁ := mul_le_mul_of_nonneg_left (K.odd_weight (K.hp.le.trans ht) hl)
    (mul_nonneg K.Ap.le (sub_nonneg.mpr hl))
  have h₂ := mul_le_mul_of_nonneg_left (K.taper ht hl) (K.hp.le.trans ht)
  linarith only [h₁, h₂]

private theorem physical_bound (hk : K.Window k) (ht : 0 ≤ t) (hl : t ≤ 1) :
    k * K.physical k t ≤
      (k - t) * ((k * (K.R + K.δ) - K.gainSum * K.L) * (1 - t) * (K.x - t) - k * t * K.X) := by
  have hx := sub_nonneg.mpr (hl.trans K.hx.le)
  have htk := sub_nonneg.mpr (hl.trans (K.hx.le.trans (K.xz.le.trans hk.above.le)))
  have h₁ : K.τ * (K.x - t) ≤ K.h - t := by
    unfold h u
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1 - K.τ by linarith only [K.half])]
  have h₂ : K.δ * (K.x - t) ≤ K.A * K.J * (K.h - t) := by
    linarith only [mul_le_mul_of_nonneg_right K.credit_scaled hx,
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg K.Ap.le K.gain)]
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (mul_nonneg hk.pos.le htk) ht)
  have h₄ : (k - t) * K.L ≤ k * (K.z - t) := by
    unfold L
    linarith only [mul_nonneg hk.pos.le (sub_nonneg.mpr hl), mul_nonneg ht K.hL.le,
      congrArg (fun r : ℝ ↦ t * r) (show K.L = K.z - 1 by rfl)]
  have h₅ := mul_le_mul_of_nonneg_left h₄
    (mul_nonneg K.sum_pos.le (mul_nonneg (sub_nonneg.mpr hl) hx))
  have hp : K.P t = ((K.R + K.δ) * (1 - t) + K.δ * t) * (K.x - t) - t * (K.X + (1 - t)) := by
    unfold P X L v
    ring
  unfold physical cubic quadratic E
  rw [hp]
  linarith only [h₃, h₅, mul_nonneg (mul_nonneg (mul_nonneg hk.pos.le htk) ht)
    (sub_nonneg.mpr hl)]

theorem low_bound (hk : K.Window k) (ht : K.p ≤ t) (hl : t ≤ 1) :
    K.w * K.D * K.physical k t ≤ K.A * K.quadratic k t * K.O t := by
  have hx := sub_nonneg.mpr (hl.trans K.hx.le)
  have htk := sub_nonneg.mpr (hl.trans (K.hx.le.trans (K.xz.le.trans hk.above.le)))
  have h₁ := mul_le_mul_of_nonneg_left (K.physical_bound hk (K.hp.le.trans ht) hl)
    (mul_pos K.hw K.hD).le
  have h₂ := mul_le_mul_of_nonneg_left (K.face hk)
    (mul_nonneg htk (mul_nonneg (sub_nonneg.mpr hl) hx))
  have h₃ := mul_le_mul_of_nonneg_left (K.odd_bound ht hl) (mul_nonneg htk hk.pos.le)
  apply le_of_mul_le_mul_left _ hk.pos
  unfold quadratic O
  linarith only [h₁, h₂, h₃]

end
end SPR.N5.FixedFirst.Frame
