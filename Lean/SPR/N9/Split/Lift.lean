import SPR.N9.Split.Floor

/-!
# A single Lipschitz comparison replaces both curvature arguments
-/

namespace SPR.N9.Split

noncomputable section

variable {c s t e q a u : ℝ}

theorem gain_one (hc : c ≤ 1) (ht : 1 ≤ t) : 1 ≤ gain c t := by
  have hh := (div_le_one (zero_lt_one.trans_le ht)).mpr (hc.trans ht)
  unfold gain
  linarith only [ht,hh]

theorem gain_lip (hc : c ≤ 1) (hs : 1 ≤ s) (ht : s ≤ t) :
    gain c t - gain c s ≤ 3/2 * (t - s) := by
  have hp := zero_lt_one.trans_le hs
  have hq := hp.trans_le ht
  have ha : c ≤ s * t := hc.trans (one_le_mul_of_one_le_of_one_le hs (hs.trans ht))
  have h : c/s - c/t ≤ t-s := by
    rw [div_sub_div _ _ hp.ne' hq.ne',div_le_iff₀ (mul_pos hp hq)]
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht)]
  unfold gain
  linarith only [h]

theorem inc_price (hc : 0 < c) (he : 0 ≤ e) (hq : 0 < q) (hu : q < 2) :
    3/2 * inc c e q < c/q := by
  have hm : inc c e q < c / (1+q) := by
    unfold inc
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_pos hc (by positivity : 0 < 1 + q)]
  apply lt_trans (mul_lt_mul_of_pos_left hm (by norm_num : (0:ℝ)<3/2))
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) hq]
  linarith only [mul_pos hc (sub_pos.mpr hu)]

/-- Shift by any positive fraction. The extra multiplier pays the full
loss in the lower bound with no second-derivative argument. -/
theorem lift_gain (hc : 0 < c) (hu : c < 1) (he : 0 ≤ e) (hq : 0 < q) (hh : q < 2)
    (hp : 0 < u) (hl : u < 1) :
    bound c e q < (1 + c/q*u) * gain c (1 + inc c e q * (1-u)) := by
  let A := inc c e q
  let t := 1 + A * (1-u)
  have ha : 0 < A := inc_pos hc he hq.le
  have ht : 1 ≤ t := le_add_of_nonneg_right (mul_pos ha (sub_pos.mpr hl)).le
  have hm : t ≤ 1 + A := add_le_add_right
    (mul_le_of_le_one_right ha.le (sub_le_self _ hp.le)) _
  have h₁ := gain_lip hu.le ht hm
  have h₂ := mul_lt_mul_of_pos_right (inc_price hc he hq hh) hp
  have h₃ := mul_le_mul_of_nonneg_left (gain_one hu.le ht) (mul_pos (div_pos hc hq) hp).le
  change gain c (1+A) < (1+c/q*u)*gain c t
  change 3/2 * A * u < _ at h₂
  have heq : 1 + A - t = A * u := by unfold t; ring
  rw [heq] at h₁
  linarith only [h₁,h₂,h₃]
end
end SPR.N9.Split

