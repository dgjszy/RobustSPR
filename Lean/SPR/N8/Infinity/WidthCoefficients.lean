import SPR.N8.Infinity.Polynomials

/-!
# Coefficient bounds inherited from the ordinary width of degree at most four

The transformed polynomial is a positive combination of products of
four linear forms. Each constant in these forms is no larger than the
corresponding linear coefficient. The first two binomial bounds are
four and six times the original evaluation at v.
-/

namespace SPR.N8.Infinity.Model

open Polynomial

noncomputable section

variable (M : Model)

/-- Common multiplier in the coefficient tests. -/
def d := M.scale * M.D.eval M.v

theorem d_pos : 0 < M.d := mul_pos M.scale_pos M.width

theorem width_backward :
    (M.widthSide 1 X).coeff 1 = M.d := by
  rw [widthSide,d,eval4 M.degD]
  simp only [one_mul,Coeff.first,mul_coeff_zero,coeff_add,coeff_one,coeff_X,
    coeff_C,mul_one,widthPoly,pow_succ,pow_zero]
  norm_num

theorem width_first :
    (M.widthSide X 1).coeff 1 ≤ M.d * M.chart.O := by
  have he : (M.widthSide X 1).coeff 1 = M.scale * M.D.eval M.i * M.chart.O := by
    rw [widthSide,eval4 M.degD]
    simp only [mul_one,Coeff.first,mul_coeff_zero,coeff_add,coeff_one,coeff_X,coeff_C,
      widthPoly,pow_succ,pow_zero]
    norm_num
    ring
  rw [he,d]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (increasing M.nonneg M.i_pos.le M.iv.le) M.scale_pos.le)
    (zero_lt_one.trans M.chart.oo).le

theorem width_linear :
    (M.widthPoly X 1).coeff 1 ≤ 4 * M.D.eval M.v := by
  have he : (M.widthPoly X 1).coeff 1 =
      M.D.coeff 0*4 + M.D.coeff 1*(M.v+3*M.i) +
      M.D.coeff 2*(2*M.i^2+2*M.v*M.i) + M.D.coeff 3*(M.i^3+3*M.i^2*M.v) +
      M.D.coeff 4 * (4*M.i^3*M.v) := by
    simp only [widthPoly,mul_one,Coeff.first,mul_coeff_zero,coeff_add,coeff_one,
      coeff_X,coeff_C,pow_succ,pow_zero]
    norm_num
    ring
  have hp := M.i_pos
  have hv := M.v_pos
  have hh := M.iv.le
  have h₁ := M.nonneg 1
  have h₂ := M.nonneg 2
  have h₃ := M.nonneg 3
  have h₄ := M.nonneg 4
  rw [he,eval4 M.degD]
  calc
    _ ≤ M.D.coeff 0*4 + M.D.coeff 1*(M.v+3*M.v) +
        M.D.coeff 2*(2*M.v^2+2*M.v*M.v) + M.D.coeff 3*(M.v^3+3*M.v^2*M.v) +
        M.D.coeff 4 * (4*M.v^3*M.v) := by gcongr
    _ = _ := by ring

theorem width_quadratic :
    (M.widthPoly X 1).coeff 2 ≤ 6 * M.D.eval M.v := by
  have he : (M.widthPoly X 1).coeff 2 =
      M.D.coeff 0*6 + M.D.coeff 1*(3*M.v+3*M.i) +
      M.D.coeff 2*(M.i^2+4*M.v*M.i+M.v^2) + M.D.coeff 3*(3*M.i^2*M.v+3*M.i*M.v^2) +
      M.D.coeff 4 * (6*M.i^2*M.v^2) := by
    simp only [widthPoly,mul_one,Coeff.second,Coeff.first,mul_coeff_zero,coeff_add,coeff_one,
      coeff_X,coeff_C,pow_succ,pow_zero]
    norm_num
    ring
  have hp := M.i_pos
  have hv := M.v_pos
  have hh := M.iv.le
  have h₁ := M.nonneg 1
  have h₂ := M.nonneg 2
  have h₃ := M.nonneg 3
  have h₄ := M.nonneg 4
  rw [he,eval4 M.degD]
  calc
    _ ≤ M.D.coeff 0*6 + M.D.coeff 1*(3*M.v+3*M.v) +
        M.D.coeff 2*(M.v^2+4*M.v*M.v+M.v^2) + M.D.coeff 3*(3*M.v^2*M.v+3*M.v*M.v^2) +
        M.D.coeff 4 * (6*M.v^2*M.v^2) := by
      gcongr
    _ = _ := by ring

theorem width_third :
    (M.widthSide X 1).coeff 3 ≤ M.d * (4 + 6 * M.chart.H) := by
  have he : (M.widthSide X 1).coeff 3 =
      M.scale*((M.widthPoly X 1).coeff 1 + M.chart.O * (M.widthPoly X 1).coeff 2) := by
    simp only [widthSide,mul_one,Coeff.third,Coeff.second,Coeff.first,mul_coeff_zero,
      coeff_add,coeff_X,coeff_C]
    norm_num
    ring
  rw [he,d]
  calc
    _ ≤ M.scale*(4*M.D.eval M.v+M.chart.O*(6*M.D.eval M.v)) := by
      have ho := zero_lt_one.trans M.chart.oo
      have hp := M.scale_pos
      gcongr
      · exact M.width_linear
      · exact M.width_quadratic
    _ = M.scale * M.D.eval M.v * (4+6*M.chart.O) := by ring
    _ ≤ _ := by
      have hp := M.scale_pos
      have hw := M.width
      gcongr
      exact M.chart.ho.le

end
end SPR.N8.Infinity.Model
