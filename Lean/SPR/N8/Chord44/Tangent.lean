import SPR.N8.Chord44.ChordMap
import SPR.N8.Infinity.Polynomials

/-!
# The two slopes as first coefficients

Read the homogeneous identity in both charts. The same upper residual
drops out in degree zero and degree one. Keep the coefficient identities
without division until all the relevant factors are known to be positive.
-/

namespace SPR.N8.Chord44

open Polynomial Infinity.Coeff

noncomputable section

def Form.expr (U : Form) (x y : ℝ[X]) :=
  C U.a * x ^ 4 + C U.b * x ^ 3 * y + C U.c * x ^ 2 * y ^ 2 + C U.d * x * y ^ 3 + C U.e * y ^ 4

namespace Expanded.Sheets

variable {P : Expanded} (D : P.Sheets)

def lowerSide (x y : ℝ[X]) :=
  (x + C P.T * y) ^ 2 * (x + C P.X * y) ^ 2 * D.Q.expr x y

def widthSide (P : Expanded) (x y : ℝ[X]) :=
  let s := x+y
  (x + C P.B * y) * (x + C P.toLayout.S * y) * (x + C P.H * y) * (x + C P.L * y)*
    ((x + C P.A * y) * (s ^ 3 + C P.u * y * s ^ 2 + C P.v * y ^ 2 * s + C P.w * y ^ 3) +
      C P.rem * x^2 * y^2)

theorem polynomial_identity (x y : ℝ[X]) (h : ∀ t : ℝ, 0 < t → x.eval t + y.eval t ≠ 0) :
    D.lowerSide x y - widthSide P x y =
      C (scale (P := P)) * (x^2*y^2*D.O.expr x y) := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℝ)).mono
  intro t ht
  simp only [Set.mem_setOf_eq,lowerSide,widthSide,Form.expr,eval_sub,eval_add,
    eval_mul,eval_pow,eval_C]
  exact D.identity _ _ (h t ht)

theorem forward :
    D.lowerSide 1 X - widthSide P 1 X = C (scale (P := P)) * (1^2*X^2*D.O.expr 1 X) := by
  exact D.polynomial_identity _ _ (fun t ht ↦ by rw [eval_one,eval_X]; positivity)

theorem backward :
    D.lowerSide X 1 - widthSide P X 1 = C (scale (P := P)) * (X^2*1^2*D.O.expr X 1) := by
  exact D.polynomial_identity _ _ (fun t ht ↦ by rw [eval_one,eval_X]; positivity)

theorem constant :
    P.T ^ 2 * P.X ^ 2 * D.Q.e = P.B * P.toLayout.S * P.H * P.L * (P.A * P.R) := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval 0) D.backward
  simpa [lowerSide,widthSide,Form.expr,R,sub_eq_zero] using h

theorem slope₁ :
    D.Q.b + 2 * P.T + 2 * P.X = P.B + P.toLayout.S + P.H + P.L + P.A + 3 + P.u := by
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff 1) D.forward
  dsimp only at h
  simp only [coeff_sub,lowerSide,widthSide,Form.expr,pow_succ,pow_zero,
    first,mul_coeff_zero,coeff_add,coeff_X,coeff_C,D.monic] at h
  norm_num [coeff_one] at h
  linarith only [h]

theorem slope₂ :
    P.T ^ 2 * P.X ^ 2 * D.Q.d + (2 * P.T * P.X ^ 2 + 2 * P.X * P.T ^ 2) * D.Q.e =
      ((P.B + P.toLayout.S) * P.H * P.L + P.B * P.toLayout.S * (P.H + P.L)) * (P.A * P.R)
      + P.B * P.toLayout.S * P.H * P.L * (P.R + P.A * (3 * P.R - (P.u + 2 * P.v + 3 * P.w))) := by
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff 1) D.backward
  dsimp only at h
  simp only [coeff_sub,lowerSide,widthSide,Form.expr,pow_succ,pow_zero,
    first,mul_coeff_zero,coeff_add,coeff_X,coeff_C] at h
  norm_num [coeff_one] at h
  unfold R
  linarith only [h]

end Expanded.Sheets
end
end SPR.N8.Chord44
