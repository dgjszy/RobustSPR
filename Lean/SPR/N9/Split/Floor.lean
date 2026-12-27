import SPR.N9.Split.Shape

/-!
# An endpoint comparison for the uniform seventeen-twelfths bound
-/

namespace SPR.N9.Split

noncomputable section

variable {c e q z : ℝ}

theorem low_end (hc : 0 < c) (hq : 0 ≤ q) (hz : q ≤ z) :
    inc c 0 0 ≤ inc c q q ∨ inc c z z ≤ inc c q q := by
  have hs := hq.trans hz
  unfold inc
  have h₀ : 0 < (1+c+0)*(1+(0:ℝ)) := by positivity
  have h₁ : 0 < (1+c+q)*(1+q) := by positivity
  have h₂ : 0 < (1+c+z)*(1+z) := by positivity
  rcases le_total (c*(c+q)) (1-c) with h|h
  · left
    rw [div_le_div_iff₀ h₀ h₁]
    linarith only [mul_nonneg (mul_nonneg hc.le hq) (sub_nonneg.mpr h)]
  right
  rw [div_le_div_iff₀ h₂ h₁]
  have hh := h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs)
    (add_nonneg hc.le hq) : c*(c+q) ≤ (c+z)*(c+q))
  linarith only [mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hz)) (sub_nonneg.mpr hh)]

theorem inc_increase (hc : 0 < c) (hq : 0 ≤ q) (he : q ≤ e) :
    inc c q q ≤ inc c e q := by
  have := hq.trans he
  unfold inc
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr he)) (by positivity : 0 ≤ 1 + q)]

theorem bound_drop (hc : 0 < c) (he : 0 ≤ e) (hq : 0 ≤ q) (hz : q < z) :
    bound c e z < bound c e q := by
  have h := hq.trans hz.le
  apply gain_strict hc.le (add_pos zero_lt_one (inc_pos hc he h))
  exact add_lt_add_right (div_lt_div_of_pos_left (by positivity) (by positivity)
    (mul_lt_mul_of_pos_left (add_lt_add_right hz 1) (by positivity))) _

theorem floor_gain (hc : 0 < c) (hu : c < 1) (hq : 0 ≤ q)
    (hh : q ≤ 2 - 3 * c / 2) (he : q ≤ e) : 17/12 < bound c e q := by
  rcases low_end hc hq hh with h|h
  · exact (endpoint_zero hc hu).trans_le (gain_mono hc.le
      (add_pos zero_lt_one (inc_pos hc le_rfl le_rfl))
      (add_le_add_right (h.trans (inc_increase hc hq he)) _))
  exact (endpoint_high hc hu).trans_le (gain_mono hc.le
    (add_pos zero_lt_one (inc_pos hc (hq.trans hh) (hq.trans hh)))
    (add_le_add_right (h.trans (inc_increase hc hq he)) _))
end
end SPR.N9.Split

