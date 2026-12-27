import SPR.N9.CrossedPrice.Move

/-!
# Comparing the coefficients at the fixed weak root

The two late factors have the same sign when the fourth power test
has nonnegative cost. On the left the negative contribution from c
pays one of the two positive contributions from the first pin.
-/
namespace SPR.N9.CrossedPrice
noncomputable section

variable {z c d s u v x L : ℝ}

def startCost (z s v x : ℝ) :=
  2 + (x - z) * (1 / (s - z) + 2 / (v - z))

def endCost (c d s v z x : ℝ) :=
  2 - (x - z) * weight c d s v x

theorem cost_pos (hs : z < s) (hv : s < v) (hx : v < x) :
    2 ≤ startCost z s v x := by
  have h₁ := sub_pos.mpr hs
  have h₂ := sub_pos.mpr (hs.trans hv)
  have h₃ := sub_pos.mpr (hs.trans (hv.trans hx))
  exact le_add_of_nonneg_right (by positivity)

theorem start_strict (hc : z < c) (hu : c < u) (hd : z < d)
    (hx : z < x) (v : ℝ) :
    2 + (x - z) * weight c d u v z < startCost z u v x := by
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_left _ (sub_pos.mpr hx)
  have h₁ := one_div_lt_one_div_of_lt (sub_pos.mpr hc) (sub_lt_sub_right hu z)
  have h₃ := one_div_pos.mpr (sub_pos.mpr hd)
  have neg (a : ℝ) : 1 / (z - a) = -(1 / (a - z)) := by rw [← div_neg, neg_sub]
  rw [weight, neg c, neg d, neg u, neg v,← mul_one_div 2 (v - z)]
  linarith only [h₁, h₃]

theorem end_increase (hz : z < x) (hs : s < u) (hu : u < x) (c d v : ℝ) :
    endCost c d s v z x ≤ endCost c d u v z x := by
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hz.le)
  have h₁ := one_div_lt_one_div_of_lt (sub_pos.mpr hu) (sub_lt_sub_left hs x)
  unfold weight
  linarith only [h₁]

def panel₀ (c d s v z x : ℝ) :=
  ratio c d s v x * endCost c d s v z x - ratio c d s v z * startCost z s v x

def panel₄ (c d s v z x : ℝ) :=
  ratio c d s v x * (endCost c d s v z x - 4) * (x - z) ^ 4

theorem move (hc : z < c) (hs : c < s) (hu : s < u) (hv : u < v) (hd : z < d)
    (hx : v < x) (he : d < x)
    (hl : 0 ≤ L) (ha : L ≤ panel₀ c d s v z x)
    (hb : L * (v - z) ^ 4 ≤ panel₄ c d s v z x) :
    L ≤ panel₀ c d u v z x ∧ L * (v - z) ^ 4 ≤ panel₄ c d u v z x := by
  have hz := hc.trans hs
  have h₁ := hz.trans (hu.trans hv)
  have h₂ := hs.trans (hu.trans (hv.trans hx))
  have hr := right_more h₂ he hu (hv.trans hx) hx
  have hp := right_pos h₂ he (hu.trans (hv.trans hx)) hx
  have hq := hp.trans_le hr
  have ht := end_increase (h₁.trans hx) hu (hv.trans hx) c d v
  have hn : 0 ≤ endCost c d s v z x - 4 := by
    have hm := (mul_nonneg hl (pow_nonneg (sub_nonneg.mpr h₁.le) 4)).trans hb
    exact nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_left hm (pow_pos (sub_pos.mpr (h₁.trans hx)) 4)) hp
  constructor
  · refine ha.trans (sub_le_sub (mul_le_mul hr ht (by linarith only [hn]) hq.le) ?_)
    have hf := cost_pos (hz.trans hu) hv hx
    have hg : startCost z u v x ≤ startCost z s v x := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (h₁.trans hx).le)
      exact add_le_add_left
        (one_div_le_one_div_of_le (sub_pos.mpr hz) (sub_le_sub_right hu.le _)) _
    exact mul_le_mul (left_less hc hd hz hu h₁) hg (by linarith only [hf])
      (left_pos hc hd hz h₁).le
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hr (sub_le_sub_right ht _) hn hq.le) (by positivity))

end
end SPR.N9.CrossedPrice
