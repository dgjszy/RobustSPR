import SPR.N9.CrossedMean.Linear

/-!
# Keeping the entire first derivative at the earlier end

Only the early coefficient is truncated at zero. This is needed because
the rational prefactor decreases as the hidden pin moves to the right.
-/
namespace SPR.N9.CrossedMean
noncomputable section
open CrossedPrice SPR.N8 Polynomial

variable {W : ℝ[X]} {z x c d u v s : ℝ}

def fee (c d s v z x : ℝ) := max 0 (2 + (x - z) * weight c d s v z)

theorem strict_early (hz : z < x) (hs : z < s) (hu : s < u) (c d v : ℝ) :
    2 + (x - z) * weight c d u v z < fee c d s v z x := by
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_left _ (sub_pos.mpr hz)
  have ht := one_div_lt_one_div_of_lt (sub_pos.mpr hs) (sub_lt_sub_right hu z)
  have neg (a : ℝ) : 1 / (z - a) = -(1 / (a - z)) := by rw [← div_neg, neg_sub]
  rw [weight, weight, neg u, neg s]
  linarith only [ht]

theorem deriv_nonneg (hw : Middle.Width W) (hz : 0 < z) :
    0 ≤ W.derivative.eval z := by
  have he := hw.slope_nonneg hz
  rwa [Middle.slope, le_div_iff₀ (hw.pos _ hz), zero_mul] at he

theorem early_grows (hw : Middle.Width W) (hz : 0 < z) (hc : z < c) (hd : z < d)
    (hs : z < s) (hu : s < u) (hv : u < v) (hx : v < x) :
    ratio c d u v z * action W (2 + (x - z) * weight c d u v z) (x - z) z <
      ratio c d s v z * action W (fee c d s v z x) (x - z) z := by
  have hvz := hs.trans (hu.trans hv)
  have ht := hvz.trans hx
  have h₁ := left_pos hc hd (hs.trans hu) hvz
  have h₂ := left_less hc hd hs hu hvz
  have h₃ := strict_early ht hs hu c d v
  have he : 0 ≤ action W (fee c d s v z x) (x - z) z :=
    add_nonneg (mul_nonneg (le_max_left _ _) (hw.pos z hz).le)
      (mul_nonneg (sub_nonneg.mpr ht.le) (deriv_nonneg hw hz))
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right h₂ he)
  exact mul_lt_mul_of_pos_left (add_lt_add_left (mul_lt_mul_of_pos_right h₃ (hw.pos _ hz)) _) h₁

theorem late_grows (hw : Middle.Width W) (hz : z < x) (ha : 0 < x)
    (hc : c < x) (hd : d < x) (hs : s < u) (hu : u < x) (hv : v < x)
    (ht : (x - z) * (4 / x) ≤ endCost c d s v z x) :
    ratio c d s v x * action W (endCost c d s v z x) (-(x - z)) x ≤
      ratio c d u v x * action W (endCost c d u v z x) (-(x - z)) x := by
  have h₁ := width_cap hw ha le_rfl
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hz.le)
  have h₃ := mul_le_mul_of_nonneg_right ht (hw.pos x ha).le
  have he : 0 ≤ action W (endCost c d s v z x) (-(x - z)) x := by
    unfold action
    linarith only [h₂, h₃]
  apply le_trans (mul_le_mul_of_nonneg_right (right_more hc hd hs hu hv) he)
  apply mul_le_mul_of_nonneg_left _ (right_pos hc hd hu hv).le
  exact add_le_add_left (mul_le_mul_of_nonneg_right (end_increase hz hs hu c d v)
    (hw.pos x ha).le) _

end
end SPR.N9.CrossedMean
