import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# One-sided Taylor bound for quartic widths

The sharp coefficient only depends on the two arguments. For the
product with a falling line the tangent comparison works even when
the product itself is not concave over the entire positive half-line.
-/
namespace SPR.N9.Earlier
noncomputable section
open Polynomial

variable {W : ℝ[X]} {u v d : ℝ}

def loss (u v : ℝ) := 3*v^2 + 2*u*v + u^2

/-- The extremal distribution is supported at zero and four. -/
theorem chord (hw : ∀ i, 0 ≤ W.coeff i) (hd : W.natDegree ≤ 4)
    (hu : 0 < u) (hv : u < v) :
    4 * v ^ 3 * (W.eval u - W.eval v + (v - u) * W.derivative.eval v) ≤
      (v - u) ^ 2 * loss u v * W.derivative.eval v := by
  have h := W.natDegree_derivative_le
  rw [eval_eq_sum_range' (show W.natDegree < 5 by omega),
    eval_eq_sum_range' (x := v) (show W.natDegree < 5 by omega),
    eval_eq_sum_range' (show W.derivative.natDegree < 4 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  have a := hu.trans hv
  have b := sub_pos.mpr hv
  have h₀ : 0 ≤ (v-u)^2 * (W.coeff 1 * loss u v +
      W.coeff 2 * (2*v*(v+u)^2) + W.coeff 3 * v^2 * (v^2+2*u*v+3*u^2)) := by
    have h₁ := hw 1
    have h₂ := hw 2
    have h₃ := hw 3
    unfold loss
    positivity
  unfold loss at h₀ ⊢
  linarith only [h₀]

theorem ceiling (hu : 0 < u) (hv : u < v) (hd : 3 * (d - v) ≤ v) :
    (d - u) * loss u v ≤ 4 * v ^ 3 := by
  have a := hu.trans hv
  have b := sub_pos.mpr hv
  have h : 0 ≤ u*(3*u^2+2*u*v+v^2) := by positivity
  have e := mul_le_mul_of_nonneg_right hd (show 0 ≤ loss u v by unfold loss; positivity)
  unfold loss at e ⊢
  linarith only [e,h]

end
end SPR.N9.Earlier
