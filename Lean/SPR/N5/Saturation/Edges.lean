import SPR.N5.Saturation.Polynomial

/-!
# First and middle contact identities for the cubic correction

The coefficient of the square that vanishes at x stays nonnegative
below the second odd root. Above it the first coefficient budget applies.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

variable {t k : ℝ}

private theorem head_identity (t : ℝ) :
    K.P t * K.E t + t * (K.h - t) * (K.O t - K.J * K.A * K.E t) =
      K.gainSum * (K.E t)^2 +
        (t - 1)^2 * (K.headCost * t - (K.y - K.δ) * K.x^2) := by
  have h₂ := K.matched
  unfold P E O h gainSum headCost
  rw [← K.m_eq]
  unfold v u L j at h₂
  unfold v u y j
  linear_combination -t * (K.x - t) * (t - 1) * h₂

private theorem head_lower (ht : 0 ≤ t) :
    K.R * (K.E t)^2 ≤ K.P t * K.E t + t * (K.h - t) * (K.O t - K.J * K.A * K.E t) := by
  have h₁ := mul_nonneg (sq_nonneg (t - 1)) (add_nonneg
    (add_nonneg (mul_nonneg K.dh (sq_nonneg (t - K.x)))
      (mul_nonneg (sub_nonneg.mpr K.δ_y) (sq_nonneg t)))
    (mul_nonneg (sub_nonneg.mpr K.first) ht))
  rw [K.head_identity]
  unfold gainSum E headCost
  linarith only [h₁]

private theorem middle_lower (ht : 0 ≤ t) :
    K.R * (K.E t)^2 ≤ K.P t * K.E t + t * (K.h - t) * K.V t := by
  have h₁ := mul_nonneg (sq_nonneg (t - K.x))
    (add_nonneg (mul_nonneg (sub_nonneg.mpr K.δ_l) ht) K.dh)
  unfold P E V h v u
  unfold L at h₁
  linear_combination h₁

theorem first_low (hk : K.Window k) (ht : 0 ≤ t) (hl : t ≤ k) :
    0 ≤ K.physical k t * K.E t + t * K.quadratic k t * K.O t := by
  have h₁ := mul_le_mul_of_nonneg_left (K.head_lower ht) (sub_nonneg.mpr hl)
  have h₂ := mul_nonneg (K.correction_coef hk ht) (sq_nonneg (K.E t))
  unfold physical cubic quadratic
  linarith only [h₁, h₂]

theorem middle_all (hk : K.Window k) (ht : 0 ≤ t) (hl : t ≤ k) :
    0 ≤ K.cubic k t * K.E t + t * K.quadratic k t * K.V t := by
  have h₁ := mul_le_mul_of_nonneg_left (K.middle_lower ht) (sub_nonneg.mpr hl)
  have h₂ := mul_nonneg (K.correction_coef hk ht) (sq_nonneg (K.E t))
  unfold cubic quadratic
  linarith only [h₁, h₂]

private theorem large_t (hk : K.Window k) (ht : k ≤ t) :
    0 ≤ K.gainSum * (k - K.z) * (t - K.x)^2 +
      (k - t) * (K.headCost * t - (K.y - K.δ) * K.x^2) := by
  have hp := hk.pos.trans_le ht
  have hx : t * (t - k) ≤ (t - K.x)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hk.twice hp.le,
      mul_lt_mul_of_pos_left K.xz hp, sq_nonneg K.x]
  linarith only [mul_le_mul_of_nonneg_left hx (mul_pos K.sum_pos (sub_pos.mpr hk.above)).le,
    mul_le_mul_of_nonneg_right hk.first (mul_nonneg hp.le (sub_nonneg.mpr ht)),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr K.δ_y)) (sq_nonneg K.x)]

theorem first_high (hk : K.Window k) (ht : k ≤ t) :
    0 ≤ K.physical k t * K.E t + t * K.quadratic k t * K.O t := by
  have h₁ := mul_nonneg (sq_nonneg (t - 1)) (K.large_t hk ht)
  have h₂ := congrArg (fun r : ℝ ↦ (k - t) * r) (K.head_identity t)
  unfold physical cubic quadratic E
  unfold E at h₂
  linarith only [h₁, h₂]

theorem last_mid (ht : K.x ≤ t) (hl : t ≤ k) :
    0 ≤ K.cubic k t * K.F t + K.A * t * K.quadratic k t * K.V t := by
  have hp := K.xp.trans_le ht
  have he : 0 ≤ K.E t := mul_nonneg (sub_nonneg.mpr (K.hx.le.trans ht)) (sub_nonneg.mpr ht)
  have h₁ := mul_nonneg (sub_nonneg.mpr hl) (K.lastCorner hp.le)
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg K.sum_pos.le he)
    (sub_nonneg.mpr (K.px.le.trans ht))) (sq_nonneg (t - K.z))
  unfold cubic quadratic F
  unfold F at h₁
  linarith only [h₁, h₂]

end
end SPR.N5.FixedFirst.Frame
