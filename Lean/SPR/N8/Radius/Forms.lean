import SPR.N8.Slope.Eliminant

/-!
# Polynomials for the sharp curvature budget

The inputs are four times the two inverse distances A and e. The
intercepts are scaled by 64 and the slopes by 16. The width comparison
also includes the factor five and the common power of four.
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open Lean.Grind.CommRing Slope.Test

section

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def v (m : ℕ) (a e : R) := N (16*m*(m-1)) - N 2*e*(N (4*(m-1))+a)
def w (m : ℕ) (e : R) := N 2*(N (4*(m-1))-e)
def a₀ (a e : R) := N 2*a*v 4 a e+N 2*a^2*(N 12-e)
def a₁ (a e : R) := N 2*a*w 4 e+N 2*a^2
def b₀ (a e : R) := a₀ a e-(a+e)*(v 4 a e-N 2*a^2)
def b₁ (a e : R) := a₁ a e-(a+e)*w 4 e

def c₀ (m d : ℕ) (a e : R) :=
  let z := a+N 2*e
  N d * (N 2 * a ^ 2) * z ^ m * z - N 20 * e * (z - N 4) ^ m * v m a e
def c₁ (m d : ℕ) (a e : R) :=
  let z := a+N 2*e
  N d * (N 2 * a ^ 2) * z ^ m - N 20 * e * (z - N 4) ^ m * w m e

def upper (a e : R) := (a+e-N 4)*a₁ a e-b₀ a e
def atThree (a e : R) := N 12*upper a e+(a+e-N 4)*a₀ a e

def leftTest (m d : ℕ) (a e : R) :=
  b₁ a e * c₀ m d a e + upper a e * c₁ m d a e
def rightTest (m d : ℕ) (a e : R) :=
  N 12 * b₁ a e * c₀ m d a e + atThree a e * c₁ m d a e

end

abbrev Poly := Expr → Expr → Expr

def test (f : Poly) (k l r : ℕ) :=
  Slope.Mixed.test (f (N k + .var 3) (N l + N (r - l) * .var 0))

end
end SPR.N8.Radius
