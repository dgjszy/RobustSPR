import SPR.N8.Infinity.Weight

/-!
# Eliminating the far factors without increasing the denominator

The true sum T+C-1 determines J. The larger contact product bounds J
but is not substituted into the entire left rational function.
-/

namespace SPR.N8.Infinity

noncomputable section

/-- Transport a strict comparison by a nonnegative multiplicative bound. -/
theorem transport {a b c d p q : ℝ} (hd : 0 < d) (hp : 0 < p) (ha : 0 ≤ a)
    (h : b * d < a * c) (hle : c * p ≤ d * q) : b * p < a * q := by
  apply lt_of_mul_lt_mul_right _ hd.le
  calc
    _ = b*d*p := mul_right_comm ..
    _ < a*c*p := mul_lt_mul_of_pos_right h hp
    _ = a*(c*p) := mul_assoc ..
    _ ≤ a*(d*q) := mul_le_mul_of_nonneg_left hle ha
    _ = _ := by ac_rfl

namespace Chart

variable (c : Chart)

/-- Far-root loss normalized by Q. -/
def J := (c.T+c.C-1)/c.Q

/-- Lower bound for the retained contact product. -/
def u := c.J/c.w^2

theorem sum_gt : 1 < c.T + c.C - 1 := by linarith only [c.topt,c.topc]
theorem J_pos : 0 < c.J := div_pos (zero_lt_one.trans c.sum_gt) c.qp
theorem JQ : c.J * c.Q = c.T + c.C - 1 := div_mul_cancel₀ _ c.qp.ne'
theorem u_pos : 0 < c.u := div_pos c.J_pos (sq_pos_of_pos c.w_pos)
theorem uw : c.u * c.w ^ 2 = c.J := div_mul_cancel₀ _ (sq_pos_of_pos c.w_pos).ne'

theorem far_pair {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 1) :
    (c.P + 1) * (c.P + c.J * c.Q * x) ≤ (c.P + c.T * x) * (c.P + c.C) := by
  rw [c.JQ]
  have hp := mul_nonneg (sub_nonneg.mpr c.topc.le)
    (add_nonneg (mul_nonneg c.pp.le (sub_nonneg.mpr hx))
      (mul_nonneg (sub_nonneg.mpr c.topt.le) hx₀))
  linarith only [hp]

/-- The gain from replacing the first real residual by one is spent
before the far factors are estimated. -/
theorem left_loss {γ x : ℝ} (hc : γ ≤ 1) (hx : 0 ≤ x) (ht : x ≤ 1) :
    (c.P + γ * x) * (c.P + 1) ^ 4 * (c.P * (c.P + c.J * c.Q * x) ^ 4) ≤
    ((c.P + c.T * x) * (c.P + c.l) * (c.P + c.C) * (c.P + x) ^ 4) * (c.P + c.J * c.Q) ^ 3 := by
  have hp := c.pp
  have hj := c.J_pos
  have hq := c.qp
  have hl := c.lp
  have h₁ : (c.P+1)*(c.P+c.J*c.Q*x) ≤ (c.P+x)*(c.P+c.J*c.Q) := by
    rw [c.JQ]
    nlinarith only [mul_nonneg hp.le
      (mul_nonneg (sub_nonneg.mpr c.sum_gt.le) (sub_nonneg.mpr ht))]
  have h₂ := c.far_pair hx ht
  have h₃ := mul_le_of_le_one_left hx hc
  have h₄ := c.tp
  have h₅ := c.cp
  calc
    _ = (c.P+γ*x) * (c.P * (((c.P+1)*(c.P+c.J*c.Q*x)) *
          ((c.P+1)*(c.P+c.J*c.Q*x))^3)) := by
      simp only [mul_pow,show 4 = 3+1 by rfl,pow_succ]
      ac_rfl
    _ ≤ (c.P+x) * ((c.P+c.l) * (((c.P+c.T*x)*(c.P+c.C)) *
          ((c.P+x)*(c.P+c.J*c.Q))^3)) := by
      have hpl : c.P ≤ c.P+c.l := le_add_of_nonneg_right hl.le
      exact mul_le_mul (add_le_add_right h₃ _) (mul_le_mul hpl
        (mul_le_mul h₂ (pow_le_pow_left₀ (by positivity) h₁ 3) (by positivity)
          (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      simp only [mul_pow,show 4 = 3+1 by rfl,pow_succ]
      ac_rfl

end Chart

namespace Model

variable (M : Model)

theorem J_cap : M.chart.J < M.chart.cap := by
  apply lt_of_mul_lt_mul_right _ M.chart.qp.le
  rw [M.chart.JQ]
  exact M.weight_sum

theorem J_w : M.chart.J < M.chart.w ^ 2 := M.J_cap.trans M.chart.cap_upper

theorem J_one : M.chart.J < 1 := M.J_cap.trans M.chart.cap_one

theorem u_contact : M.chart.u < M.chart.contact := by
  rw [Chart.u,div_lt_iff₀ (sq_pos_of_pos M.chart.w_pos)]
  exact M.J_cap

theorem u_one : M.chart.u < 1 := M.u_contact.trans M.chart.contact_lt

end Model

end
end SPR.N8.Infinity
