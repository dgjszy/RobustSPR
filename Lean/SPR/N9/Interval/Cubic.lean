import SPR.N9.Interval.Physical

/-!
# Cubic Hermite divided differences of the same ordinary width
-/

namespace SPR.N9.Interval

noncomputable section


open Polynomial SPR.N8

/-- This inequality is invariant under an arbitrary common translation to the right. -/
theorem cubic_value {E : ℝ[X]} (he : Middle.Width E) (u v : ℝ) :
    (v - u) * (E.derivative.eval u + E.derivative.eval v) + 2 * (E.eval u - E.eval v) =
      (v - u) ^ 3 * (E.coeff 3 + 2 * (u + v) * E.coeff 4) := by
  have hd := he.degree
  have hd' := E.natDegree_derivative_le
  have e (x : ℝ) := eval_eq_sum_range' (p := E) (x := x)
    (show E.natDegree < 5 by omega)
  have d (x : ℝ) := eval_eq_sum_range' (p := E.derivative) (x := x)
    (show E.derivative.natDegree < 4 by omega)
  rw [d,d,e,e]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  ring

/-- Removing the principal value and derivative needs only local agreement to first order. -/
theorem cubic_price {E : ℝ[X]} (he : Middle.Width E)
    {u v : ℝ} (hu : 0 < u) (hv : u < v) {H : ℝ → ℝ}
    (h₁ : H u = E.eval u) (h₂ : H v = E.eval v)
    (e₁ : HasDerivAt H (E.derivative.eval u) u)
    (e₂ : HasDerivAt H (E.derivative.eval v) v) :
    0 ≤ (v - u) * (deriv H u + deriv H v) + 2 * (H u - H v) := by
  rw [e₁.deriv,e₂.deriv,h₁,h₂,cubic_value he u v]
  have := he.coeff 3
  have := he.coeff 4
  have := hu.trans hv
  have := sub_pos.mpr hv
  positivity

end
end SPR.N9.Interval

