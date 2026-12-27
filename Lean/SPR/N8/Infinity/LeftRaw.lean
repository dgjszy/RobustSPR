import SPR.N8.Infinity.FarFactors

/-!
# Left comparison before normalization by Q

The spectral inequality is strict even at parameter zero. The sign of
the mixed coefficient of the quadratic can be retained when useful.
-/

namespace SPR.N8.Infinity.Model

open Set Layout

noncomputable section

variable (M : Model) {t : ℝ}

/-- Majorant for the transformed second-degree factor. -/
theorem quad_upper (ht : 0 ≤ t) :
    M.chart.P ^ 2 + 2 * M.n * M.chart.P * t + M.N * t ^ 2 ≤ (M.chart.P + M.chart.H * t) ^ 2 := by
  have hl := M.n_le.trans M.radius_le
  nlinarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg M.chart.pp.le ht),
    mul_le_mul_of_nonneg_right M.radius_sq (sq_nonneg t)]

theorem quad_positive (t : ℝ) :
    0 ≤ M.chart.P ^ 2 + 2 * M.n * M.chart.P * t + M.N * t ^ 2 := by
  nlinarith only [sq_nonneg (M.chart.P+M.n*t),mul_le_mul_of_nonneg_right M.n_sq (sq_nonneg t)]

/-- Both left bounds follow by choosing the quadratic majorant X. -/
theorem left_raw (ht : t ∈ Ico (0 : ℝ) 1) {X : ℝ}
    (hX : M.chart.P ^ 2 + 2 * M.n * M.chart.P * t + M.N * t ^ 2 ≤ X) :
    let c := M.chart
    (c.P - c.P * t) * (c.P + c.Q * t) * (c.P - c.A) * (c.P + c.R) * (c.P * (c.P + c.J * c.Q *
      t) ^ 4) <
    ((c.P - c.A * t) * (c.P - c.contact * c.P * t)) ^ 2 * X * (c.P + c.J * c.Q) ^ 3 := by
  let c := M.chart
  have he := M.exact_left ht
  have hp := c.pp
  have hq := c.qp
  have hj := c.J_pos
  have h₀ := ht.1
  have hl := c.lp
  have hc := c.cp
  have hb := c.tp
  have hγ := M.gamma_pos
  let w := c.P^2+2*M.n*c.P*t+M.N*t^2
  have hw : 0 ≤ w := M.quad_positive t
  have hy : 0 < c.P-c.Y*t :=
    sub_pos.mpr ((mul_lt_of_lt_one_right c.yp ht.2).trans (c.ya.trans (c.az.trans c.zp)))
  have hz : 0 < c.P-c.Z*t := sub_pos.mpr ((mul_lt_of_lt_one_right c.zpos ht.2).trans c.zp)
  have ha : ((c.P-c.Y*t)*(c.P-c.Z*t))^2 * w ≤
      ((c.P-c.A*t)*(c.P-c.contact*c.P*t))^2 * X :=
    mul_le_mul (pow_le_pow_left₀ (mul_pos hy hz).le (c.left_sum h₀) _) hX hw (sq_nonneg _)
  change (c.P-c.P*t)*(c.P+c.Q*t)*(c.P-c.A)*(c.P+c.R) * (c.P*(c.P+c.J*c.Q*t)^4) <
    ((c.P-c.A*t)*(c.P-c.contact*c.P*t))^2 * X * (c.P+c.J*c.Q)^3
  apply transport (by show 0 < (c.P+c.T*t)*(c.P+c.l)*(c.P+c.C)*(c.P+t)^4; positivity)
    (by positivity) ((mul_nonneg (sq_nonneg _) hw).trans ha) _ (c.left_loss M.vc.2 h₀ ht.2.le)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right ha
    (by change 0 ≤ (c.P+M.γ*t)*(c.P+1)^4; positivity))
  dsimp only [third,fourth,L₁] at he
  simp only [mul_one] at he
  convert he using 1
  · dsimp only [c]
    ac_rfl
  · dsimp only [c,w]
    rw [mul_pow]
    ac_rfl

end
end SPR.N8.Infinity.Model
