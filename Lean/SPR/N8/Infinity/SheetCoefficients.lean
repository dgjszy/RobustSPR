import SPR.N8.Infinity.Polynomials

/-!
# The coefficient readings on the two low sheets

At the common constant the first coefficient is written logarithmically.
For the third coefficient the first sheet contributes a lower bound
and the second one is kept exactly, including its signed mixed term.
-/

namespace SPR.N8.Infinity.Model

open Polynomial Coeff

noncomputable section

variable (M : Model)

theorem backward_first :
    (M.sheet₀ 1 X).coeff 1 - (M.sheet₁ 1 X).coeff 1 =
      2 * (M.chart.g + M.chart.F + M.chart.H + M.chart.Y + M.chart.Z - M.n) + M.β - M.γ := by
  simp only [sheet₀,sheet₁,pow_two,Coeff.first,mul_coeff_zero,coeff_add,coeff_sub,
    coeff_X,coeff_one,coeff_C]
  norm_num
  ring

theorem low_first :
    (M.sheet₀ X 1).coeff 1 =
      M.volume * (2 / M.chart.g + 2 / M.chart.F + 2 / M.chart.H + 1 / M.β) := by
  have hg := M.chart.gp
  have hf := M.chart.fp
  have hh := M.chart.hp
  have hb := M.bp
  rw [← M.volume_low]
  simp only [sheet₀,pow_two,mul_one,Coeff.first,mul_coeff_zero,coeff_add,coeff_X,coeff_C]
  norm_num
  field_simp
  ring

theorem high_first :
    (M.sheet₁ X 1).coeff 1 =
      M.volume * (-2 / M.chart.Y - 2 / M.chart.Z + 1 / M.γ + 2 * M.n / M.N) := by
  have hy := M.chart.yp
  have hz := M.chart.zpos
  have hc := M.gamma_pos
  have hn := zero_lt_one.trans M.N_gt
  rw [← M.volume_high]
  simp only [sheet₁,pow_two,mul_one,Coeff.first,mul_coeff_zero,coeff_add,coeff_sub,coeff_X,coeff_C]
  norm_num
  field_simp
  ring

theorem low_third :
    M.chart.F ^ 2 * M.chart.H ^ 2 +
      2 * (2 * M.chart.g + M.β) * M.chart.F * M.chart.H * (M.chart.F + M.chart.H) ≤
    (M.sheet₀ X 1).coeff 3 := by
  let c := M.chart
  have he : (M.sheet₀ X 1).coeff 3 =
      c.F^2*c.H^2 + 2*(2*c.g+M.β)*c.F*c.H*(c.F+c.H) +
      ((c.g^2+2*c.g*M.β)*(c.F^2+4*c.F*c.H+c.H^2)+c.g^2*M.β*2*(c.F+c.H)) := by
    simp only [sheet₀,pow_two,mul_one,Coeff.third,Coeff.second,Coeff.first,mul_coeff_zero,coeff_add,
      coeff_X,coeff_C]
    norm_num
    dsimp only [c]
    ring
  rw [he]
  have hg := c.gp
  have hf := c.fp
  have hh := c.hp
  have hb := M.bp
  exact le_add_of_nonneg_right (by positivity)

theorem high_third :
    let c := M.chart
    (M.sheet₁ X 1).coeff 3 =
      c.Y ^ 2 * c.Z ^ 2 - 2 * c.Y * c.Z * (c.Y + c.Z) * (M.γ + 2 * M.n) +
      (c.Y ^ 2 + 4 * c.Y * c.Z + c.Z ^ 2) * (M.N + 2 * M.n * M.γ) -
        2 * (c.Y + c.Z) * M.γ * M.N := by
  simp only [sheet₁,pow_two,mul_one,Coeff.third,Coeff.second,Coeff.first,
    mul_coeff_zero,coeff_add,coeff_sub,
    coeff_X,coeff_C]
  norm_num
  ring

end
end SPR.N8.Infinity.Model
