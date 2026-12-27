import SPR.N8.Infinity.Adaptive

/-!
# Clearing the denominator at the moving left test

When m = 2-α the two factors 1-α cancel at t=1/m.
The remaining comparison only involves k/J and the contact product,
after bounding the two ratios with w.
-/

namespace SPR.N8.Infinity

open Set

noncomputable section

namespace Adaptive

variable {m a v k w j : ℝ}

private theorem scaled (hm : 1 < m) (ha : a = 2 - m)
    (h : (1 - 1 / m) * (k + 1 / m) * (1 - a) * (k + j * (1 / m)) ^ 4 * (k + w) <
      ((1 - a * (1 / m)) * (1 - v * (1 / m))) ^ 2 * k * (k + j) ^ 3 * (k + w * (1 / m)) ^ 2) :
    (m * k + 1) * (m * k + j) ^ 4 * (k + w) <
      4 * (m - v) ^ 2 * k * (k + j) ^ 3 * (m * k + w) ^ 2 := by
  have hp := zero_lt_one.trans hm
  have e₁ : 1-1/m = (1-a)/m := by rw [ha]; field_simp; ring
  have e₂ : 1-a*(1/m) = 2*(1-a)/m := by rw [ha]; field_simp; ring
  have e₃ (x : ℝ) : k+x*(1/m) = (m*k+x)/m := by field_simp
  have e₄ : k+1/m = (m*k+1)/m := by field_simp
  have e₅ : 1-v*(1/m) = (m-v)/m := by field_simp
  rw [e₁,e₂,e₃,e₃,e₄,e₅] at h
  have hh : 0 < 1-a := by linarith
  field_simp at h
  convert h using 1
  ring

theorem eliminate (hm : 1 < m) (hm' : m < 2) (hw : 0 < w) (hw' : w < 1)
    (hk : 0 < k) (hj : 0 < j) (hv : 0 < v) (hv' : v < 1) (hc : j < v * w ^ 2)
    (h : (m * k + 1) * (m * k + j) ^ 4 * (k + w) < 4 * (m - v) ^ 2 * k * (k + j) ^ 3 * (m *
      k + w) ^ 2) :
    v < 2 / 3 := by
  let t := k/j
  have ht : 0 < t := div_pos hk hj
  have he : k = t*j := (div_mul_cancel₀ k hj.ne').symm
  have h₁ : 0 < m := zero_lt_one.trans hm
  have h₂ : 0 < m*k+w := by positivity
  have h₃ : k ≤ v*t*w := by
    calc
      _ = t*j := he
      _ ≤ t*(v*w) := mul_le_mul_of_nonneg_left
        (hc.le.trans (mul_le_mul_of_nonneg_left
          (pow_le_of_le_one hw.le hw'.le (by decide)) hv.le)) ht.le
      _ = _ := by ring
  have h₄ : (m*k+w)*(v*t+1) ≤ (k+w)*(m*v*t+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr h₃)]
  have h₅ : (m*k+w)^2*(v*t+1) ≤ ((m*k+1)*(k+w))*(m*v*t+1) := by
    rw [pow_two,mul_assoc,mul_assoc (m*k+1)]
    exact mul_le_mul (by linarith) h₄ (by positivity) (by positivity)
  apply impossible ht hm hm' hv hv'
  have h₆ : (m*k+j)^4*(v*t+1) < 4*(m-v)^2*k*(k+j)^3*(m*v*t+1) := by
    apply transport (a := 4*(m-v)^2*k*(k+j)^3) (by positivity) (by positivity)
      (by positivity) _ h₅
    exact (show (m*k+j)^4*((m*k+1)*(k+w)) = _ by
      rw [← mul_assoc,mul_comm ((m*k+j)^4)]).trans_lt h
  apply lt_of_mul_lt_mul_right _ (pow_pos hj 4).le
  rw [he] at h₆
  rw [show m*(t*j)+j = (m*t+1)*j by ring,show t*j+j=(t+1)*j by ring,
    mul_pow,mul_pow] at h₆
  convert h₆ using 1
  · rw [mul_right_comm]
  · rw [show 4 = 3+1 by rfl,pow_succ j]
    simp only [mul_assoc,mul_comm,mul_left_comm]

end Adaptive

namespace Model

variable (M : Model)

/-- Exact adaptive comparison in the four variables, retaining the contact product. -/
theorem moving_test :
    let c := M.chart
    let m := 2-c.α
    (m * c.k + 1) * (m * c.k + c.J) ^ 4 * (c.k + c.w) <
      4 * (m - c.contact) ^ 2 * c.k * (c.k + c.J) ^ 3 * (m * c.k + c.w) ^ 2 := by
  let c := M.chart
  let m := 2-c.α
  have hm : 1 < m := by dsimp [m]; linarith only [c.α_lt]
  have hp := zero_lt_one.trans hm
  have hh : 1/m ∈ Ico (0:ℝ) 1 := ⟨(one_div_pos.mpr hp).le,(div_lt_one hp).mpr hm⟩
  have ht : 1/2 ≤ 1/m :=
    one_div_le_one_div_of_le hp (by dsimp [m]; linarith only [c.α_pos])
  exact Adaptive.scaled (a := c.α) hm (by unfold c; ring) (M.price_large hh ht)

/-- Sharp enough to recover both coefficient tests, without a separate pole table. -/
theorem contact_bound : M.chart.contact < 2 / 3 :=
  Adaptive.eliminate (m := 2-M.chart.α) (by linarith only [M.chart.α_lt])
    (by linarith only [M.chart.α_pos]) M.chart.w_pos M.chart.w_one M.chart.k_pos
    M.chart.J_pos M.chart.contact_pos M.chart.contact_lt M.J_cap M.moving_test

theorem radius_lower : 3 / 2 < M.chart.H := by
  have h := M.radius_cost.trans_le (mul_le_mul M.contact_bound.le M.radius_le
    M.radius_pos.le (by norm_num))
  linarith

end Model

end
end SPR.N8.Infinity
