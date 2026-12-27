import SPR.N8.Infinity.LeftBound

/-!
# A direct bound for the retained contact product

Use the moving test 1/(2-α) and r = k/J. All dependence on w disappears
by comparing two increasing ratios. A single two-variable identity
bounds the product by 2/3, replacing an independent pole estimate.
-/

namespace SPR.N8.Infinity.Adaptive

noncomputable section

variable {v m t k j w : ℝ}

private theorem base (ht : 0 < t) :
    0 ≤ 32 * t ^ 5 + 48 * t ^ 4 - 48 * t ^ 3 - 40 * t ^ 2 + 42 * t + 27 := by
  rw [show 32*t^5 + 48*t^4 - 48*t^3 - 40*t^2 + 42*t + 27 =
    (t-1)^2*(28*t^3+52*t^2+28*t) + 18*(t^2-1)^2 + 4*t^5+34*t^4+14*t+9 by ring]
  positivity

/-- Bernstein expansion in m, with the only signed coefficient handled by squares. -/
theorem edge (ht : 0 < t) (hm : 1 < m) (hm' : m < 2) :
    4 * (m - 2 / 3) ^ 2 * t * (t + 1) ^ 3 * (m * (2 / 3) * t + 1) ≤
      (m * t + 1) ^ 4 * ((2 / 3) * t + 1) := by
  have ha := sub_pos.mpr hm'
  have hb := sub_pos.mpr hm
  have hc := base ht
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 27)
  rw [show 27 * ((m*t+1)^4*((2/3)*t+1) - 4*(m-2/3)^2*t*(t+1)^3*(m*(2/3)*t+1)) =
    (m-1)^4 * (32*t^5+48*t^4-48*t^3-40*t^2+42*t+27) +
    (2-m)*(m-1)^3 * (64*t^5+288*t^4+480*t^3+496*t^2+348*t+108) +
    (2-m)^2*(m-1)^2 * (96*t^5+540*t^4+1152*t^3+1230*t^2+684*t+162) +
    (2-m)^3*(m-1) * (56*t^5+336*t^4+780*t^3+884*t^2+492*t+108) +
    (2-m)^4 * (10*t^5+63*t^4+156*t^3+190*t^2+114*t+27) by ring]
  positivity

/-- Beyond the proposed boundary the upper price can only fall. -/
theorem falling (ht : 0 < t) (hm : 1 < m) (hm' : m < 2)
    (hv : 2 / 3 ≤ v) (hv' : v < 1) :
    (m - v) ^ 2 * (m * v * t + 1) * ((2 / 3) * t + 1) ≤
      (m - 2 / 3) ^ 2 * (m * (2 / 3) * t + 1) * (v * t + 1) := by
  have hp := sub_pos.mpr (hv'.trans hm)
  have ha := sub_pos.mpr hm
  have h₁ : (m-v)*(m-1) ≤ m*(2/3)+v := by
    have h₂ := mul_le_mul (show m-v ≤ 4/3 by linarith)
      (show m-1 ≤ 1 by linarith) ha.le (by norm_num : (0:ℝ) ≤ 4/3)
    linarith
  have hvm : 0 < v := by linarith
  have hm₀ : 0 < m := by linarith
  have h₂ : (m-v)*(m-1)*t ≤ (m*(2/3)*t+1)*(v*t+1) := by
    nlinarith only [mul_le_mul_of_nonneg_right h₁ ht.le,
      show 0 ≤ m*v*t^2 by positivity]
  have h₃ : (m-v)^2*(m-1)*t ≤ (2*m-v-2/3)*((m*(2/3)*t+1)*(v*t+1)) := by
    rw [show (m-v)^2*(m-1)*t = (m-v)*((m-v)*(m-1)*t) by ring]
    exact mul_le_mul (by linarith) h₂ (by positivity) (by linarith)
  have hw := sub_nonneg.mpr hv
  linear_combination (v-2/3)*h₃

theorem impossible (ht : 0 < t) (hm : 1 < m) (hm' : m < 2) (hv : 0 < v) (hv' : v < 1)
    (h : (m * t + 1) ^ 4 * (v * t + 1) < 4 * (m - v) ^ 2 * t * (t + 1) ^ 3 * (m * v * t + 1)) :
    v < 2 / 3 := by
  by_contra! h₁
  have h₂ := mul_le_mul_of_nonneg_left (falling ht hm hm' h₁ hv')
    (show 0 ≤ 4*t*(t+1)^3 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (edge ht hm hm') (show 0 ≤ v*t+1 by positivity)
  have h₄ := mul_lt_mul_of_pos_right h (show 0 < (2/3)*t+1 by positivity)
  linarith only [h₂,h₃,h₄]

end
end SPR.N8.Infinity.Adaptive
