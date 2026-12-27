import SPR.N8.Infinity.LinearScale

/-!
# Two strict alternatives for the linear coefficient

Transport the inverse-position term together with Q². The bound
JQ > 1 is used only in expressions increasing in this product.
-/

namespace SPR.N8.Infinity

noncomputable section

namespace Chart

variable (c : Chart)

/-- Common right-hand expression before multiplication by J². -/
def limit (b : ℝ) := 3*c.J+2*((1+c.α)*c.k+b)

theorem limit_mono {a b : ℝ} (h : a ≤ b) : c.limit a ≤ c.limit b := by
  unfold limit
  gcongr

theorem cost_transport (m e : ℝ) (hm : 1 ≤ m)
    (h : m * (c.α * c.k ^ 2) * c.Q ^ 2 < c.limit e) :
    c.α * c.k ^ 2 < c.limit e * c.J ^ 2 := by
  have ha := c.α_pos
  have hk := c.k_pos
  have hj := c.J_pos
  have hh : 1 < c.J*c.Q := by rw [c.JQ]; exact c.sum_gt
  have hl : 1 ≤ m*(c.J*c.Q)^2 :=
    one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hh.le)
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right h (sq_pos_of_pos hj))
  have hv := mul_le_mul_of_nonneg_right hl (show 0 ≤ c.α*c.k^2 by positivity)
  convert hv using 1 <;> ring

theorem cost_inverse (m e : ℝ) (hm : 2 / 3 + 4 / c.P ≤ m)
    (h : m * (c.α * c.k ^ 2) * c.Q ^ 2 < c.limit e) :
    (2 * c.k + 12 * c.J) * (c.α * c.k ^ 2) < 3 * c.k * (c.limit e * c.J ^ 2) := by
  have ha := c.α_pos
  have hk := c.k_pos
  have hj := c.J_pos
  have hh : 1 < c.J*c.Q := by rw [c.JQ]; exact c.sum_gt
  have hl : 2*c.k+12*c.J ≤ 3*c.k*(m*(c.J*c.Q)^2) := by
    calc
      _ ≤ 2*c.k*(c.J*c.Q)^2+12*c.J*(c.J*c.Q) := by
        exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh.le))
          (le_mul_of_one_le_right (by positivity) hh.le)
      _ = 3*c.k*((2/3+4/c.P)*(c.J*c.Q)^2) := by
        have hq := c.qp
        rw [← c.PQ]
        field_simp
        ring
      _ ≤ _ := by gcongr
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right h (sq_pos_of_pos hj)) (by positivity : 0 < 3*c.k))
  convert mul_le_mul_of_nonneg_right hl (show 0 ≤ c.α*c.k^2 by positivity) using 1
  ring

end Chart

namespace Model

variable (M : Model)

/-- The first test pair for a nonnegative center. -/
theorem positive_linear (hn : 0 ≤ M.n) :
    let c := M.chart
    let H := c.limit (1+c.w^2)*c.J^2
    c.α * c.k ^ 2 < H ∨ (2 * c.k + 12 * c.J) * (c.α * c.k ^ 2) < 3 * c.k * H := by
  have hh := M.normalized_cost (e := 1) (by simpa using hn)
  have hk := hh.trans_le (M.chart.limit_mono M.chart.spread_one)
  rcases M.linear_alt with h | h
  · exact .inl (M.chart.cost_transport _ _ h hk)
  · exact .inr (M.chart.cost_inverse _ _ h hk)

theorem n_lower : -M.chart.H ≤ M.n := by
  have hp := M.chart.hp
  nlinarith only [M.n_sq,M.radius_sq,hp]

/-- For a negative center the full unit multiplier is available. -/
theorem negative_linear (hn : M.n ≤ 0) :
    let c := M.chart
    c.α * c.k ^ 2 < c.limit (1 + 2 * c.w ^ 2) * c.J ^ 2 ∨
      c.α * c.k ^ 2 < c.limit (3 * c.w) * c.J ^ 2 := by
  have hh := M.normalized_cost (e := 2) (by linarith only [M.n_lower])
  rcases M.chart.spread_two with h | h
  · exact .inl (M.chart.cost_transport _ _ (M.linear_neg hn)
      (hh.trans_le (M.chart.limit_mono h)))
  · exact .inr (M.chart.cost_transport _ _ (M.linear_neg hn)
      (hh.trans_le (M.chart.limit_mono h)))

end Model

end
end SPR.N8.Infinity
