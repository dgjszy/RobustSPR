import SPR.N8.Infinity.LinearTests

/-!
# Comparing the third coefficients

The new lower bound H > 3/2 suffices to absorb all terms carrying the
factor 2g+β. The remaining signed term uses e = 1 or 2 according to
the sign of n. No ordering of the two last true roots is used.
-/

namespace SPR.N8.Infinity.Model

noncomputable section

variable (M : Model) {e : ℝ}

theorem absorb :
    4 + 6 * M.chart.H < 2 * M.chart.F * M.chart.H * (M.chart.F + M.chart.H) := by
  let c := M.chart
  have hl := M.radius_lower
  have hh := c.hp
  have hf := c.rh.trans c.fr
  have h₁ : (3:ℝ)/2 < c.F := hl.trans hf
  calc
    _ < 2*(3/2)*c.H*(3/2+3/2) := by change 4+6*c.H < _; linarith
    _ ≤ 2*c.F*c.H*(c.F+c.H) := by gcongr

theorem reduced_third (hn : -(e - 1) * M.chart.H ≤ M.n) :
    let c := M.chart
    (c.F * c.H) ^ 2 <
      2 * (c.F + e * c.H + c.A + c.P) * (4 + 6 * c.H) + (M.sheet₁ Polynomial.X 1).coeff 3 := by
  have h := congrArg (fun P : Polynomial ℝ ↦ P.coeff 3) M.forward
  dsimp only at h
  rw [Polynomial.coeff_sub] at h
  have ha := mul_lt_mul_of_pos_left M.absorb
    (show 0 < 2*M.chart.g+M.β by
      have hg := M.chart.gp
      have hb := M.bp
      positivity)
  have hp := M.chart.hp
  have hb := mul_lt_mul_of_pos_right (M.lead_bound hn)
    (by positivity : 0 < 4+6*M.chart.H)
  linarith only [M.low_third,h,M.width_third,ha,hb]

theorem center_term (he : 1 ≤ e) (hn : -(e - 1) * M.chart.H ≤ M.n) :
    let c := M.chart
    (-2) * c.Y * c.Z * (c.Y + c.Z) * (M.γ + 2 * M.n) ≤
      4 * (e - 1) * c.A * c.P * (c.A + c.P) * c.H := by
  let c := M.chart
  have hy := c.yp
  have hz := c.zpos
  have hh := c.hp
  have hd := sub_nonneg.mpr he
  calc
    _ = 2*c.Y*c.Z*(c.Y+c.Z)*(-(M.γ+2*M.n)) := by dsimp only [c]; ring
    _ ≤ 2*c.Y*c.Z*(c.Y+c.Z)*(2*(e-1)*c.H) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hn,M.gamma_pos]
    _ ≤ 2*c.A*c.P*(c.A+c.P)*(2*(e-1)*c.H) := by
      have hap := c.ap
      have hpp := c.pp
      have ha := c.ya.le
      have hp := c.zp.le
      gcongr
    _ = _ := by ring

theorem upper_third (he : 1 ≤ e) (hn : -(e - 1) * M.chart.H ≤ M.n) :
    let c := M.chart
    (M.sheet₁ Polynomial.X 1).coeff 3 ≤
      (c.A * c.P) ^ 2 + (c.A ^ 2 + 4 * c.A * c.P + c.P ^ 2) * (c.H ^ 2 + 2 * c.H) +
        4 * (e - 1) * c.A * c.P * (c.A + c.P) * c.H := by
  let c := M.chart
  have hy := c.yp
  have hz := c.zpos
  have hh := c.hp
  have hap := c.ap
  have ha := c.ya.le
  have hp := c.zp.le
  have hn' := M.n_le.trans M.radius_le
  have h₁ : M.N+2*M.n*M.γ ≤ c.H^2+2*c.H := by
    have hu := mul_le_mul_of_nonneg_right hn' M.gamma_pos.le
    have hv := mul_le_of_le_one_right hh.le M.vc.2
    linarith only [hu,hv,M.radius_sq]
  have h₂ : (c.Y^2+4*c.Y*c.Z+c.Z^2)*(M.N+2*M.n*M.γ) ≤
      (c.A^2+4*c.A*c.P+c.P^2)*(c.H^2+2*c.H) := by
    apply (mul_le_mul_of_nonneg_left h₁ (by positivity :
      0 ≤ c.Y^2+4*c.Y*c.Z+c.Z^2)).trans
    gcongr
  have h₃ : (c.Y*c.Z)^2 ≤ (c.A*c.P)^2 := by gcongr
  have h₄ := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2)
    (add_pos hy hz)) M.gamma_pos) (zero_lt_one.trans M.N_gt)
  rw [M.high_third]
  have hh' := M.center_term he hn
  dsimp only [c] at *
  linarith only [h₂,h₃,h₄,hh']

end
end SPR.N8.Infinity.Model
