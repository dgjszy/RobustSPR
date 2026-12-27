import SPR.N9.FourValues.Quartic

/-!
# Six readings of a single ordinary quartic width

Use two values and two derivatives at a time to remove the constant,
linear and quadratic terms. The remaining divided difference is affine
in the sum of the two arguments. The entire reconstruction uses the true
nonnegative coordinate, not a translation by the first contact.
-/
namespace SPR.N9.FourValues
noncomputable section
open Polynomial

structure Jet where
  x : ℝ
  y : ℝ
  d : ℝ

namespace Jet

def atPoly (W : ℝ[X]) (x : ℝ) : Jet := ⟨x,W.eval x,W.derivative.eval x⟩

def second (a b : Jet) := (b.y-a.y-(b.x-a.x)*a.d)/(b.x-a.x)^2

def third (a b : Jet) :=
  ((b.d+a.d)*(b.x-a.x)-2*(b.y-a.y))/(b.x-a.x)^3

def fourth (a b c : Jet) := (third a c-third a b)/(2*(c.x-b.x))

/-- Back substitution gives the ordinary coefficients, including the one
lost when an endpoint is made monic. -/
structure Coeff where
  top : ℝ
  three : ℝ
  two : ℝ
  one : ℝ
  constant : ℝ

def build (a b c : Jet) : Coeff :=
  let z := fourth a b c
  let u := third a b-2*(a.x+b.x)*z
  let v := second a b-(2*a.x+b.x)*u-(3*a.x^2+2*a.x*b.x+b.x^2)*z
  let k := a.d-2*a.x*v-3*a.x^2*u-4*a.x^3*z
  ⟨z,u,v,k,a.y-a.x*k-a.x^2*v-a.x^3*u-a.x^4*z⟩

variable {W : ℝ[X]} {x y z : ℝ}

theorem expand (h : W.natDegree ≤ 4) (t : ℝ) :
    W.eval t = W.coeff 0 + W.coeff 1*t + W.coeff 2*t^2 + W.coeff 3*t^3 + W.coeff 4*t^4 ∧
    W.derivative.eval t = W.coeff 1 + 2*W.coeff 2*t + 3*W.coeff 3*t^2 + 4*W.coeff 4*t^3 := by
  have he : W = C (W.coeff 0) + C (W.coeff 1)*X + C (W.coeff 2)*X^2 +
      C (W.coeff 3)*X^3 + C (W.coeff 4)*X^4 := by
    simpa [Finset.sum_range_succ] using W.as_sum_range_C_mul_X_pow' (n := 5) (by omega)
  constructor
  · conv => lhs; rw [he]
    simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X]
  · conv => lhs; rw [he]
    simp only [derivative_add,derivative_mul,derivative_C,derivative_X,derivative_X_pow,
      eval_mul,eval_add,eval_pow,eval_C,eval_X,eval_zero,eval_one]
    norm_num
    ring

theorem second_eq (h : W.natDegree ≤ 4) (hxy : x < y) :
    second (atPoly W x) (atPoly W y) =
      W.coeff 2+(2*x+y)*W.coeff 3+(3*x^2+2*x*y+y^2)*W.coeff 4 := by
  simp only [second,atPoly,(expand h x).1,(expand h y).1,(expand h x).2]
  rw [div_eq_iff (pow_ne_zero 2 (sub_pos.mpr hxy).ne')]
  ring

theorem third_eq (h : W.natDegree ≤ 4) (hxy : x < y) :
    third (atPoly W x) (atPoly W y) = W.coeff 3+2*(x+y)*W.coeff 4 := by
  simp only [third,atPoly,(expand h x).1,(expand h y).1,(expand h x).2,(expand h y).2]
  rw [div_eq_iff (pow_ne_zero 3 (sub_pos.mpr hxy).ne')]
  ring

theorem top_eq (h : W.natDegree ≤ 4) (hxy : x < y) (hyz : y < z) :
    fourth (atPoly W x) (atPoly W y) (atPoly W z) = W.coeff 4 := by
  rw [fourth,third_eq h hxy,third_eq h (hxy.trans hyz)]
  change _ / (2*(z-y)) = _
  rw [div_eq_iff (mul_pos two_pos (sub_pos.mpr hyz)).ne']
  ring

theorem restore (h : W.natDegree ≤ 4) (hxy : x < y) (hyz : y < z) :
    build (atPoly W x) (atPoly W y) (atPoly W z) =
    ⟨W.coeff 4,W.coeff 3,W.coeff 2,W.coeff 1,W.coeff 0⟩ := by
  unfold build
  rw [top_eq h hxy hyz,third_eq h hxy,second_eq h hxy]
  simp only [atPoly,(expand h x).1,(expand h x).2,Coeff.mk.injEq]
  repeat' first | ring1 | constructor

end Jet
end
end SPR.N9.FourValues
