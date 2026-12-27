import SPR.N9.CrossedPrice.Total

/-!
# Replace the earlier contact by the fixed weak root s

Increasing the earlier contact makes both comparisons stricter whenever
the test has positive cost. A nonpositive cost is treated separately.
-/
namespace SPR.N9.CrossedPrice
noncomputable section
open Polynomial SPR.N8

variable {z x c d u v s j b K : ℝ} {M W : ℝ[X]}

theorem right_more (hc : c < x) (hd : d < x) (hs : s < u) (hu : u < x) (hv : v < x) :
    ratio c d s v x ≤ ratio c d u v x := by
  unfold ratio denom
  apply div_le_div_of_nonneg_left
    (mul_pos_of_neg_of_neg (sub_neg.mpr hc) (sub_neg.mpr hd)).le
    (sq_pos_of_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr hv)))
  exact pow_le_pow_left₀
    (mul_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr hv)).le
    (mul_le_mul_of_nonpos_right (sub_le_sub_right hs.le _) (sub_nonpos.mpr hv.le)) _

theorem left_less (hc : z < c) (hd : z < d) (hz : z < s) (hs : s < u) (hv : z < v) :
    ratio c d u v z ≤ ratio c d s v z := by
  unfold ratio denom
  apply div_le_div_of_nonneg_left (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hd)).le
    (sq_pos_of_pos (mul_pos (sub_pos.mpr hz) (sub_pos.mpr hv)))
  exact pow_le_pow_left₀ (mul_pos (sub_pos.mpr hz) (sub_pos.mpr hv)).le
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hs.le _) (sub_nonneg.mpr hv.le)) _

theorem cheaper (hz : 0 < z) (hc : z < c) (hd : z < d) (ha : c < x) (hb : d < x)
    (he : z < s) (hs : s < u) (hu : u < v) (hv : v < x)
    (h : 0 < balance c d s v z x) :
    balance c d s v z x ≤ balance c d u v z x := by
  have hx := hc.trans ha
  have hp := he.trans (hs.trans hu)
  have ho := hu.trans hv
  have hq := he.trans hs
  have hr := hs.trans ho
  have hz' := hz.trans hx
  have pos (t : ℝ) (ht : z < t) : 0 < credit t v z x := by
    have h₁ := sub_pos.mpr ht
    have h₂ := sub_pos.mpr hp
    have h₃ := sub_pos.mpr hx
    unfold credit early
    positivity
  have ht : 0 < due c d s v z x :=
    pos_of_mul_pos_right ((mul_pos (left_pos hc hd he hp) (pos s he)).trans
      (sub_pos.mp h)) (right_pos ha hb hr hv).le
  apply sub_le_sub
  · have h₁ : due c d s v z x ≤ due c d u v z x := by
      unfold due
      apply sub_le_sub_left
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx.le)
      have h₂ := one_div_lt_one_div_of_lt (sub_pos.mpr ho) (sub_lt_sub_left hs x)
      unfold weight
      linarith only [h₂]
    exact mul_le_mul (right_more ha hb hs ho hv) h₁ ht.le (right_pos ha hb ho hv).le
  have h₁ : credit u v z x ≤ credit s v z x := by
    have h₂ := one_div_lt_one_div_of_lt (sub_pos.mpr he) (sub_lt_sub_right hs z)
    unfold credit early
    linarith only [mul_lt_mul_of_pos_left h₂ (sub_pos.mpr hx)]
  exact mul_le_mul (left_less hc hd he hs hp) h₁ (pos u hq).le (left_pos hc hd he hp).le

end
end SPR.N9.CrossedPrice
