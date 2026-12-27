import SPR.N8.Infinity.SheetCoefficients
import SPR.N8.Infinity.WidthCoefficients

/-!
# A linear coefficient bound retaining the sign of the quadratic center

The scaled logarithmic difference is bounded below by one in the
nonpositive-center case. Otherwise use the two-point radius bound and
the moving test, retaining both constant and inverse-position terms.
-/

namespace SPR.N8.Infinity.Model

open Polynomial

noncomputable section

variable (M : Model)

/-- Twice the logarithmic difference in the scale of the first contact. -/
def slopeCost :=
  M.chart.g * ((2 / M.chart.g + 2 / M.chart.F + 2 / M.chart.H + 1 / M.β) -
    (-2 / M.chart.Y - 2 / M.chart.Z + 1 / M.γ + 2 * M.n / M.N))

theorem d_eq : M.d =
    2 * (M.chart.g + M.chart.F + M.chart.H + M.chart.Y + M.chart.Z - M.n) + M.β - M.γ := by
  have he := congrArg (fun P : ℝ[X] ↦ P.coeff 1) M.backward
  dsimp only at he
  rw [coeff_sub,M.backward_first,M.width_backward] at he
  exact he.symm

theorem linear_upper :
    M.volume * M.slopeCost ≤ M.chart.g * (M.d * M.chart.O) := by
  have h := congrArg (fun P : ℝ[X] ↦ P.coeff 1) M.forward
  dsimp only at h
  rw [coeff_sub,M.low_first,M.high_first,← mul_sub] at h
  unfold slopeCost
  rw [mul_left_comm,h]
  exact mul_le_mul_of_nonneg_left M.width_first M.chart.gp.le

theorem linear_lower :
    1 + M.chart.g * (1 - 2 * M.n / M.N + 4 / M.chart.P) ≤ M.slopeCost := by
  let c := M.chart
  have h₀ : c.g ≤ M.γ := (c.gl.trans_le c.lo).le.trans M.vc.1
  have h₁ := div_le_div_of_nonneg_left zero_le_one c.gp h₀
  have h₂ := div_le_div_of_nonneg_left zero_le_one M.bp M.ub.2
  have hy := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) c.yp
    (c.ya.trans (c.az.trans c.zp)).le
  have hz := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) c.zpos c.zp.le
  have hf := div_pos (by norm_num : (0:ℝ) < 2) c.fp
  have hh := div_pos (by norm_num : (0:ℝ) < 2) c.hp
  rw [div_one] at h₂
  have he : 1/c.g + (1-2*M.n/M.N+4/c.P) ≤
      ((2/c.g+2/c.F+2/c.H+1/M.β) - (-2/c.Y-2/c.Z+1/M.γ+2*M.n/M.N)) := by
    simp only [div_eq_mul_inv] at h₁ h₂ hy hz hf hh ⊢
    linarith only [h₁,h₂,hy,hz,hf,hh]
  have hh' := mul_le_mul_of_nonneg_left he c.gp.le
  rwa [mul_add c.g (1/c.g),mul_div_cancel₀ _ c.gp.ne'] at hh'

theorem linear_neg (hn : M.n ≤ 0) : 1 ≤ M.slopeCost := by
  refine le_trans ?_ M.linear_lower
  have hh := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num : (0:ℝ) ≤ 2) hn) (zero_lt_one.trans M.N_gt).le
  have hp := div_pos (by norm_num : (0:ℝ) < 4) M.chart.pp
  exact le_add_of_nonneg_right (mul_nonneg M.chart.gp.le (by linarith))

theorem linear_alt :
    1 ≤ M.slopeCost ∨ 2 / 3 + 4 / M.chart.P ≤ M.slopeCost := by
  have hc : 2*M.n/M.N ≤ 4/3 := by
    apply (div_le_iff₀ (zero_lt_one.trans M.N_gt)).mpr
    linarith only [M.linear_cost,mul_le_mul_of_nonneg_right M.contact_bound.le
      (zero_lt_one.trans M.N_gt).le]
  have hg := ((M.chart.gl.trans_le M.chart.lo).trans M.chart.one).le
  rcases le_total 0 (1-2*M.n/M.N+4/M.chart.P) with h | h
  · exact .inl ((le_add_of_nonneg_right (mul_nonneg M.chart.gp.le h)).trans M.linear_lower)
  · right
    apply le_trans _ M.linear_lower
    linarith only [hc,mul_le_mul_of_nonpos_right hg h]

theorem cost_pos : 0 < M.slopeCost := by
  rcases M.linear_alt with h | h
  · exact zero_lt_one.trans_le h
  · have hp := M.chart.pp
    exact lt_of_lt_of_le (by positivity) h

/-- Remove the common factor g from the volume and use O < H. -/
theorem linear_reduced :
    let c := M.chart
    M.slopeCost * (c.A * c.P * c.Q * c.R) < M.d * c.H := by
  let c := M.chart
  have hl := mul_pos (mul_pos (mul_pos c.ap c.pp) c.qp) c.rp
  have hv : c.g*(c.A*c.P*c.Q*c.R) < M.volume := by
    calc
      _ < c.l*(c.A*c.P*c.Q*c.R)*(c.T*c.C) := by
        exact (mul_lt_mul_of_pos_right c.gl hl).trans
          (lt_mul_of_one_lt_right (mul_pos c.lp hl) (one_lt_mul_of_lt_of_le c.topt c.topc.le))
      _ = _ := by unfold volume; dsimp only [c]; ring
  have hh := (mul_lt_mul_of_pos_right hv M.cost_pos).trans_le M.linear_upper
  rw [mul_assoc,mul_comm _ M.slopeCost] at hh
  exact (lt_of_mul_lt_mul_left hh c.gp.le).trans (mul_lt_mul_of_pos_left c.ho M.d_pos)

end
end SPR.N8.Infinity.Model
