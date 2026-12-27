import SPR.N8.Stack.Raise
import SPR.N8.Middle.Width

/-!
# Summing the five monomial comparisons with their actual weights
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

namespace Secant

open Middle

set_option maxHeartbeats 800000 in
-- The five ordinary coefficients are handled in the same normalization.
theorem weighted {D : ℝ[X]} {t p d e x : ℝ} (hx : 0 < x) (hd : Width D)
    (hs : safe t e p d 4) (hf : ¬ wins t p d) :
    (1 + t) * D.eval (x * (1 + e * t)) ≤
      d * ((1 + (1 - p) * t) * D.eval x + x * e * D.derivative.eval x * t) := by
  have term (j : ℕ) (hj : j ≤ 4) :=
    mul_le_mul_of_nonneg_left (hs hf j hj)
      (mul_nonneg (hd.coeff j) (pow_nonneg hx.le j))
  have hh := hd.degree
  have hd' := D.natDegree_derivative_le
  rw [eval_eq_sum_range' (show D.derivative.natDegree < 4 by omega),
    eval_eq_sum_range' (show D.natDegree < 5 by omega),
    eval_eq_sum_range' (show D.natDegree < 5 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  have h₀ := term 0 (by decide)
  have h₁ := term 1 (by decide)
  have h₂ := term 2 (by decide)
  have h₃ := term 3 (by decide)
  have h₄ := term 4 (by decide)
  norm_num at h₀ h₁ h₂ h₃ h₄
  linarith only [h₀,h₁,h₂,h₃,h₄]

end Secant

end
end SPR.N8.Stack
