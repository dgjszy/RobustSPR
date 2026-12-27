import SPR.N9.Quartet.Repayment

/-!
# The slope coefficient and its two simple lower bounds
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


def D := Scalar.slope M.m M.p M.k M.q - M.g

def L₀ := (4 + (8 - M.m) * M.q) / (4 * M.p) - M.g

theorem base : M.L₀ ≤ M.D := by
  have hm := M.mp
  have hp := M.pp
  unfold D L₀ Scalar.slope
  field_simp
  linarith only [sq_nonneg M.k,mul_nonneg (sq_nonneg (2 * M.k - M.m)) M.qp.le]

theorem limit_g : M.m ^ 2 * M.g < 1 + M.q := by
  apply lt_of_mul_lt_mul_right _ M.tp.le
  linarith only [M.growth,mul_pos (sq_pos_of_pos M.mp) M.gp]

theorem large_slope (hm : 2 ≤ M.m) :
    1 + M.q < 3 * M.m ^ 2 * M.D := by
  have hp := M.pp
  have hm₀ := M.mp
  have hs : 3 ≤ M.k ^ 2 + (2 - M.k) * M.m := by
    linarith only [sq_nonneg (M.k - 1),mul_nonneg (sub_nonneg.mpr M.high)
      (sub_nonneg.mpr hm)]
  have h₁ : 4 * M.p ≤ 3 * M.m * (M.k ^ 2 + M.m) := by
    linarith only [M.step,mul_nonneg hm₀.le (sq_nonneg M.k),
      mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 3 * M.m + 2 by positivity)]
  have h₂ : 4 * M.p < 3 * M.m * (M.k ^ 2 + (2 - M.k) * M.m) := by
    linarith only [M.step,hm,mul_le_mul_of_nonneg_left hs hm₀.le]
  have hh : 4 * (1 + M.q) ≤ 3 * M.m ^ 2 * Scalar.slope M.m M.p M.k M.q := by
    unfold Scalar.slope
    field_simp
    linarith only [h₁,mul_lt_mul_of_pos_right h₂ M.qp]
  unfold D
  linarith only [hh,M.limit_g]

theorem at_end (hm : 2 ≤ M.m) : 2 * M.g < 3 * (2 * M.T * M.D) := by
  apply lt_of_mul_lt_mul_left _ (sq_pos_of_pos M.mp).le
  linarith only [M.growth,mul_lt_mul_of_pos_right (M.large_slope hm) M.tp,
    mul_nonneg (mul_pos (sq_pos_of_pos M.mp) M.gp).le M.tp.le]

end Model
end
end SPR.N9.Quartet

