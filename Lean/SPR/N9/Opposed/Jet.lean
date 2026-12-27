import SPR.N9.Ratio.Residual

/-!
# Three additive power sums at one real point
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Ratio

/-- Scaled ordinary derivatives, with no division by a contact multiplicity. -/
structure Jet (t d : ℝ) (P : ℝ[X]) (a b c : ℝ) : Prop where
  one : d * P.derivative.eval t = P.eval t * a
  two : d^2 * P.derivative.derivative.eval t = P.eval t * (a^2 - b)
  three : d^3 * P.derivative.derivative.derivative.eval t = P.eval t * (a^3 - 3*a*b + 2*c)

namespace Jet

variable {P Q : ℝ[X]} {t d a b c x y z : ℝ}

theorem const (t d k : ℝ) : Jet t d (C k) 0 0 0 := by constructor <;> simp

theorem line {r : ℝ} (h : (t - r) * a = d) :
    Jet t d (X - C r) a (a^2) (a^3) := by
  constructor
  · simpa using h.symm
  · simp
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, derivative_one,
    derivative_zero, eval_zero, mul_zero, eval_sub, eval_X, eval_C, zero_eq_mul]
  right
  ring

theorem unit (t d a : ℝ) (h : t * a = d) : Jet t d X a (a^2) (a^3) := by
  simpa using (line (r := 0) (t := t) (d := d) (a := a) (by simpa))

theorem mul (h : Jet t d P a b c) (k : Jet t d Q x y z) :
    Jet t d (P*Q) (a+x) (b+y) (c+z) := by
  constructor <;> simp only [derivative_mul,map_add,eval_add,eval_mul]
  · linear_combination (Q.eval t) * h.one + (P.eval t) * k.one
  · linear_combination (Q.eval t) * h.two + (P.eval t) * k.two +
      2*d*(Q.derivative.eval t) * h.one + 2*(P.eval t)*a * k.one
  linear_combination (Q.eval t) * h.three + (P.eval t) * k.three +
    3*d*(Q.derivative.eval t)*h.two + 3*(P.eval t)*(a^2-b)*k.one +
    3*d*(P.derivative.eval t)*k.two + 3*(Q.eval t)*(x^2-y)*h.one

theorem square (h : Jet t d P a b c) : Jet t d (P^2) (2*a) (2*b) (2*c) := by
  simpa only [sq P,two_mul] using h.mul h

theorem scale (h : Jet t d P a b c) (r : ℝ) : Jet t d (C r * P) a b c := by
  simpa only [zero_add] using (const t d r).mul h

end Jet

end
end SPR.N9.Opposed

