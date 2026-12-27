import SPR.N9.Earlier.Screen
import SPR.N9.Interval.End

/-!
# Strict tangent failure after removing one double zero

The sharp term is the product of the squared distance between the two
contacts and the remaining margin in the logarithmic derivative.
-/
namespace SPR.N9.SupportCut
noncomputable section

/-- Only distances and two first-order readings are needed. -/
theorem remove {t y z F G A B U : ℝ} (ht : 0 < t) (hy : 0 < y)
    (hz : 2 * y + t < z) (ha : 0 < A)
    (hf : F = y ^ 2 * A) (hg : G = y ^ 2 * B - 2 * y * A)
    (hl : U * (y + t) ^ 2 ≤ F - t * G)
    (hc : G ≤ F * (1 / z - 2 / y)) : U < A - t * B := by
  have hz' : 0 < z := lt_trans (by positivity) hz
  have hb : B ≤ A / z := by
    rw [hf, hg] at hc
    field_simp at hc
    rw [le_div_iff₀ hz']
    apply le_of_mul_le_mul_left _ hy
    linarith only [hc]
  have hm : (2 * y + t) * B < A := by
    have he := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * y + t by positivity)
    refine he.trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ hz']
    exact (mul_lt_mul_of_pos_right hz ha).trans_eq (mul_comm _ _)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (y + t))
  rw [hf, hg] at hl
  linarith only [hl, mul_lt_mul_of_pos_left hm (sq_pos_of_pos ht)]

/-- The same gap makes the unscaled width admissible in the ordinary
quartic chord test. -/
theorem prior {d v x s : ℝ} (hv : 0 < v) (hs : s < v) (hd : v < d) (hx : d < x)
    (hc : 4 / v + 2 / (x - v) - 1 / ((x - v) + (x - s)) ≤ 1 / (d - v)) :
    3 * (d - v) ≤ v := by
  have hp := sub_pos.mpr (hd.trans hx)
  have hu := one_div_lt_one_div_of_lt hp
    (lt_add_of_pos_right _ (sub_pos.mpr (hs.trans (hd.trans hx))))
  have hg : 3 / v ≤ 1 / (d - v) := by
    rw [← mul_one_div 4 v, ← mul_one_div 2 (x - v)] at hc
    rw [← mul_one_div 3 v]
    linarith only [hc, hu, one_div_pos.mpr hp, one_div_pos.mpr hv]
  rwa [div_le_div_iff₀ hv (sub_pos.mpr hd), one_mul] at hg

theorem price {a b f g w : ℝ} (hf : 0 < f) (hb : 0 < b)
    (h : g ≤ f * a) (hc : a - w ≤ 1 / b) :
    b * g - f ≤ b * f * w := by
  rw [le_div_iff₀ hb] at hc
  linarith only [mul_le_mul_of_nonneg_left h hb.le,
    mul_le_mul_of_nonneg_left hc hf.le]

end
end SPR.N9.SupportCut
