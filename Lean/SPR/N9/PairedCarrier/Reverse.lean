import SPR.N9.CarrierGap.Ratios

/-!
# The opposite-side carrier comparison

The first pair of zeros separates the two observations. Both late
zeros are bounded above here, in contrast with the reading at h.
-/
namespace SPR.N9.PairedCarrier
noncomputable section
open CarrierGap
variable {z s u v x p q T : ℝ}

theorem reverse (hz : z < s) (hs : s ≤ u) (hu : u < v) (hv : v < x)
    (hp : x < p) (hq : p < q) (ht : q ≤ T) :
    ratio u v p q x z ≤ ratio s v T T x z := by
  have hu' := hu.trans hv
  have hn : 0 ≤ (x - u) / (u - z) :=
    (div_pos (sub_pos.mpr hu') (sub_pos.mpr (hz.trans_le hs))).le
  have h₁ : (x - u) / (u - z) ≤ (x - s) / (s - z) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (hz.trans_le hs)) (sub_pos.mpr hz)]
    linarith only [mul_nonneg (sub_nonneg.mpr hs)
      (sub_nonneg.mpr ((hz.trans_le hs).trans hu').le)]
  have hz' := (hz.trans_le hs).trans hu'
  have h₂ {a : ℝ} (ha : x < a) (hb : a ≤ T) :
      ((a - x) / (a - z)) ^ 2 ≤ ((T - x) / (T - z)) ^ 2 := by
    apply pow_le_pow_left₀ (div_pos (sub_pos.mpr ha) (sub_pos.mpr (hz'.trans ha))).le
    rw [div_le_div_iff₀ (sub_pos.mpr (hz'.trans ha)) (sub_pos.mpr ((hz'.trans ha).trans_le hb))]
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hz'.le)]
  unfold ratio
  rw [← neg_sub u z, ← neg_sub s z, div_neg, div_neg, neg_sq, neg_sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn h₁ 2) (sq_nonneg _))
    (mul_le_mul (h₂ hp (hq.le.trans ht)) (h₂ (hp.trans hq) ht)
      (sq_nonneg _) (sq_nonneg _)) (by positivity) (by positivity)

end
end SPR.N9.PairedCarrier
