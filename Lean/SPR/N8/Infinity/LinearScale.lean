import SPR.N8.Infinity.Linear

/-!
# Normalize the first coefficient estimate

The parameter e is one or two according to the sign of the quadratic
center. The first summand can be combined with the exact right position
before replacing it by the worse of its two endpoints.
-/

namespace SPR.N8.Infinity

noncomputable section

namespace Chart

variable (c : Chart)

/-- The horizontal contribution of the two right roots after scaling. -/
def spread (e : ℝ) := c.f + e*c.B

theorem spread_one : c.spread 1 ≤ 1 + c.w ^ 2 := by
  rw [spread,c.w_B,one_mul]
  nlinarith only [mul_nonneg (sub_nonneg.mpr c.f_lt.le)
    (sub_nonneg.mpr (c.B_h.trans (c.h_lt.trans c.r_one)).le)]

theorem spread_two : c.spread 2 ≤ 1 + 2 * c.w ^ 2 ∨ c.spread 2 ≤ 3 * c.w := by
  rw [spread,c.w_B]
  rcases le_total (2*c.B) 1 with h|h
  · left
    nlinarith only [mul_nonneg (sub_nonneg.mpr c.f_lt.le) (sub_nonneg.mpr h)]
  · right
    have hb : c.w ≤ 2*c.B := c.w_one.le.trans h
    have he := c.B_h.trans c.w_lower
    apply le_of_mul_le_mul_left _ c.B_pos
    nlinarith only [c.w_B,mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr hb)]

theorem lead_scale (e : ℝ) :
    (c.F + e * c.H + c.A + c.P) = c.Q * (c.f + e * c.h + (1 + c.α) * c.k) := by
  rw [show (1+c.α)*c.k = c.k+c.α*c.k by ring,mul_add,mul_add,mul_add,
    mul_comm c.Q c.f,c.FQ,mul_left_comm c.Q e,mul_comm c.Q c.h,c.HQ,
    mul_left_comm c.Q c.α,mul_comm c.Q c.k,c.PQ,c.AP]
  ring

theorem spread_le (e : ℝ) :
    (c.f + e * c.h) * c.h ≤ c.spread e * c.r := by
  have hb : c.B*c.r = c.h^2 := div_mul_cancel₀ _ c.r_pos.ne'
  rw [spread,add_mul,add_mul,mul_assoc e c.B,hb]
  nlinarith only [mul_le_mul_of_nonneg_left c.h_lt.le c.f_pos.le]

/-- Rewrite the entire left product using only Q as scale. -/
theorem scale_prod (m : ℝ) :
    m * (c.A * c.P * c.Q * c.R) = (m * (c.α * c.k ^ 2) * c.Q ^ 2) * (c.Q ^ 2 * c.r) := by
  rw [α,k,r]
  have hq := c.qp
  have hp := c.pp
  field_simp

end Chart

namespace Model

variable (M : Model)

theorem lead_bound {e : ℝ} (hn : -(e - 1) * M.chart.H ≤ M.n) :
    let c := M.chart
    M.d < (2 * c.g + M.β) + 2 * (c.F + e * c.H + c.A + c.P) := by
  rw [M.d_eq]
  linarith only [M.chart.ya,M.chart.zp,M.gamma_pos,hn]

/-- A dimensionless comparison before the two choices of spread. -/
theorem normalized_cost {e : ℝ} (hn : -(e - 1) * M.chart.H ≤ M.n) :
    let c := M.chart
    M.slopeCost * (c.α * c.k ^ 2) * c.Q ^ 2 < 3 * c.J + 2 * ((1 + c.α) * c.k + c.spread e) := by
  let c := M.chart
  have hd : M.d < c.Q*(3*c.J + 2*(c.f+e*c.h+(1+c.α)*c.k)) := by
    have hh := M.lead_bound hn
    dsimp only at hh
    rw [M.chart.lead_scale] at hh
    have hg := ((c.gl.trans_le c.lo).trans c.one)
    have hj : 1 < c.J*c.Q := c.JQ.symm ▸ c.sum_gt
    dsimp only [c] at *
    linarith only [hh,hg,hj,M.ub.2]
  have hk : 0 < 3*c.J + 2*((1+c.α)*c.k) := by
    have h₁ := c.J_pos
    have h₂ := c.k_pos
    have h₃ := c.α_pos
    positivity
  have hw : (3*c.J + 2*(c.f+e*c.h+(1+c.α)*c.k))*c.h ≤
      (3*c.J + 2*((1+c.α)*c.k+c.spread e))*c.r := by
    linarith only [c.spread_le e,mul_le_mul_of_nonneg_left c.h_lt.le hk.le]
  have hh := M.linear_reduced
  dsimp only at hh ⊢
  apply lt_of_mul_lt_mul_right _ (mul_pos (sq_pos_of_pos c.qp) c.r_pos).le
  rw [← M.chart.scale_prod]
  refine (hh.trans (mul_lt_mul_of_pos_right hd c.hp)).trans_le ?_
  change _ * c.H ≤ (3*c.J+2*((1+c.α)*c.k+c.spread e)) * (c.Q^2*c.r)
  rw [← c.HQ]
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg c.Q)]

end Model

end
end SPR.N8.Infinity
