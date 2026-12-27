import SPR.N5.Proper.Weights

/-!
# The contact at squared frequency one

The quadratic left after removing the double root is bounded below by
a square plus a multiple of t(t - (x - c) / 2). Only t < (x - c) / 2 needs
a contribution from the square.
-/

namespace SPR.N5.Proper.Frame

noncomputable section

variable (K : Frame)

private theorem gap_weight : K.x - K.c ≤ 2 * K.x * K.R := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr K.zp)
  linarith only [mul_le_mul_of_nonneg_left K.spread K.xx.le,
    mul_nonneg (sub_nonneg.mpr K.xz.le) K.xc.le, mul_nonneg (sub_nonneg.mpr K.cx) K.hp.le]

private theorem square {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K.B * K.R * (t - K.x)^2 + (K.B - 1) * t * (t - (K.x - K.c) / 2) := by
  have hb := sub_nonneg.mpr K.hb
  have h₁ := mul_nonneg (mul_pos K.bb K.rpos).le (sq_nonneg (t - K.x))
  rcases le_total ((K.x - K.c) / 2) t with h | h
  · exact add_nonneg h₁ (mul_nonneg (mul_nonneg hb ht) (sub_nonneg.mpr h))
  have h₂ : K.x^2 / 4 ≤ (t - K.x)^2 := by
    linarith only [mul_nonneg (show 0 ≤ K.x / 2 - t by linarith only [h, K.xc])
      (show 0 ≤ 3 * K.x / 2 - t by linarith only [h, K.xx, K.xc])]
  have h₃ : (K.x - K.c)^2 / 16 ≤ K.R * (t - K.x)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h₂ K.rpos.le,
      mul_le_mul_of_nonneg_right K.gap_weight K.xx.le,
      mul_nonneg (sub_nonneg.mpr K.cx) (show 0 ≤ K.x + K.c by linarith only [K.xx, K.xc])]
  have h₄ : 0 ≤ K.R * (t - K.x)^2 + t * (t - (K.x - K.c) / 2) := by
    linarith only [h₃, sq_nonneg (t - (K.x - K.c) / 4)]
  linarith only [mul_nonneg hb h₄, mul_nonneg K.rpos.le (sq_nonneg (t - K.x))]

private theorem odd_gap : (K.B - 1) * (K.x + K.c) / 2 ≤ (K.q - K.x) * (1 - K.θ) := by
  have h₁ : (K.B - 1) * (K.x + K.c) ≤ K.q - K.x := by
    linarith only [K.odd, mul_pos K.bb (sub_pos.mpr K.xz), K.hc]
  have h₂ : 0 ≤ K.q - K.x := le_trans
    (mul_nonneg (sub_nonneg.mpr K.hb) (add_pos K.xx K.xc).le) h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left K.half h₂]

/-- The upper even and lower odd edges have a common zero at 1. -/
theorem firstCorner {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K.B * K.P t * ((t - 1) * (t - K.x)) + t * (K.h - t) * ((t - 1) * (t - K.q)) := by
  have h₁ : 0 ≤ K.B * K.R * (t - K.x)^2 + (K.B - 1) * t * (t - K.x) +
      (K.q - K.x) * (1 - K.θ) * t := by
    linarith only [K.square ht, mul_le_mul_of_nonneg_right K.odd_gap ht]
  have h₂ := mul_nonneg (sq_nonneg (t - 1)) h₁
  unfold P h
  linear_combination h₂ - t * (K.x - t) * (t - 1) * K.first

end
end SPR.N5.Proper.Frame
