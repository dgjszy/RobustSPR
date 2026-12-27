import SPR.N9.Cap66.Joint

/-!
# Five gain comparisons and the corrected common quadratic
-/
namespace SPR.N9.Finish66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

/-- The coordinates are H, ℓ, δ, X/Y and the relative charge. -/
structure Box (R : Type) where
  h : R
  l : R
  d : R
  z : R
  p : R

namespace Box

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
variable (x : Box R)

def P := x.l*x.p
def Y := x.h*(N 1-x.d)
def X := x.Y*x.z
def U := N 2-x.l*x.h*(N 2+x.d)
def V := N 1+x.z
def T := x.l-x.P
def W := (N 1-x.l)*(N 2-x.l)
def D := N 4-x.l-N 3*x.P

def q₂ := N 8*x.U*x.V^2*(N 36-N 5*(N 4-x.l)^2*x.P*x.l)
def q₁ := N 120*x.U*x.V*x.T*((N 4-x.l)*x.P*x.V+N 3*x.X*x.Y*(x.V+x.l*x.X))
def q₀ := N 90*x.U*x.V^2*x.T^2 +
  N 405*x.d*(N 2+x.d)*(N 1-x.h)*(x.h*(N 2+x.d)-N 2*x.X)^2*
    (x.V+x.z*(N 1-x.d))^2

def Q (a b : R) := (x.q₂*a-x.q₁*b)*a-x.q₀*b*b
def discount (a b : R) := (N 1+x.P)*a-b

def a₀ := x.Y*(N 1+x.z+x.z^2)
def a₁ := N 3*x.d*(N 1-x.X)
def a₂ := N 3*(N 2-N 2*x.X*x.Y-x.T*(N 1-x.Y))
def a₃ := x.a₂*x.W
def a₄ := N 3*((N 1-x.X*x.Y)*x.W*(N 1-x.h) -
  (N 1-x.Y)*(x.h*x.W-(x.l+(N 1-x.l)*x.P)*(N 1-x.h)))

def b₀ := x.V
def b₁ := (N 1-x.l)*(N 1-x.P)
def b₂ := N 2*x.D
def b₃ := x.b₂*x.W+N 3*(N 5*x.W-N 2*x.l)*x.P
def b₄ := x.D*x.W*(N 1-x.h)
def gate := x.l*(N 1-x.h)-(x.h+N 2*(N 1-x.h))*x.W

end Box

inductive Sign | low | high | zero

end
end SPR.N9.Finish66
