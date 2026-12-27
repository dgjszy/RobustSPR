import SPR.N9.Pole.Rise
import SPR.N9.Quintic.Terms

/-!
# The infinity readings of the two-pole Hermite identity
-/

namespace SPR.N9.Pole

open Polynomial

noncomputable section


open Quintic

/-- Separate the term of degree five before reading the top two coefficients. -/
def rest (p : ℝ[X]) (a y e n r : ℝ) :=
  C (value p y a) * (X*(X-C y)*(X-C y)) +
    C (slope p y a) * (X*(X-C a)*(X-C y)*(X-C y)) +
    C e * ((X-C a)*(X-C a)*(X-C y)*(X-C y)) +
    C n * (X*(X-C a)*(X-C a)) -
    C r * (X*(X-C a)*(X-C a)*(X-C y))

def main (p : ℝ[X]) (a y : ℝ) := C (p.coeff 5) * (X*(X-C a)*(X-C a)*(X-C y)*(X-C y))

private theorem cubic (a k : ℝ) : Terms (C k * (X*(X-C a)*(X-C a))) 3 0 k := by
  have h := ((((Terms.line 0).times a).times a).scale k)
  rw [map_zero,sub_zero,mul_one] at h
  simpa only [h.top] using Terms.lower h.degree

theorem rest_terms (p : ℝ[X]) (a y e n r : ℝ) :
    Terms (rest p a y e n r) 3 (slope p y a + e - r)
      (value p y a - slope p y a*(a+2*y) - 2*e*(a+y) + n + r*(2*a+y)) := by
  have h := ((((cubic y (value p y a)).plus
    ((Terms.four 0 a y y).scale (slope p y a))).plus
      ((Terms.four a a y y).scale e)).plus (cubic a n)).minus
        ((Terms.four 0 a a y).scale r)
  simp only [map_zero,sub_zero] at h
  unfold rest
  convert h using 1 <;> ring

variable {p : ℝ[X]} {a b c d u v w y j e n r K : ℝ}

namespace Expansion

variable (H : Expansion p a y e n r)
include H

theorem parts : p = main p a y + rest p a y e n r := by
  apply Polynomial.funext
  intro t
  rw [H.read]
  simp only [main,rest,eval_sub,eval_add,eval_mul,eval_X,eval_C]
  ring

theorem fourth :
    p.coeff 4 + 2 * (a+y) * p.coeff 5 = slope p y a + e - r := by
  have h := (((Terms.four 0 a a y).times y).scale (p.coeff 5)).next
  rw [map_zero,sub_zero] at h
  conv => lhs; arg 1; rw [H.parts]
  rw [coeff_add,main,h,(rest_terms p a y e n r).top]
  ring

theorem third (hq : p.coeff 5 = 0) :
    p.coeff 3 + 2 * (a+y) * p.coeff 4 = value p y a + a * slope p y a + n - y*r := by
  have h : p = rest p a y e n r := by
    conv => lhs; rw [H.parts]
    simp [main,hq]
  conv => lhs; rw [h]
  rw [(rest_terms p a y e n r).top,(rest_terms p a y e n r).next]
  ring

end Expansion

end
end SPR.N9.Pole

