import SPR.N8.Slope.Cube

/-!
# The single slope comparison in five variables

The integer polynomial clears H and six powers of 2+V. The final
subtraction is nonnegative on the domain supplied by the odd width.
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

namespace Test

scoped instance : Add Expr := ⟨Expr.add⟩
scoped instance : Sub Expr := ⟨Expr.sub⟩
scoped instance : Mul Expr := ⟨Expr.mul⟩
scoped instance : Pow Expr ℕ := ⟨Expr.pow⟩
scoped instance : NatCast Expr := ⟨Expr.natCast⟩

section

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def N (n : ℕ) : R := (n : R)

/-- w, H and L in this formula are multiplied by a. -/
def form (h u t V z : R) :=
  let a := N 2+V
  let x := t*V
  let n := x*(N 1+z)
  let w := u*x
  let A := n+x
  let B := n*x
  let E := (N 1+h*n)*(N 1+h*x)
  let D := N 1-(N 1-h)*(A+h*B)
  let g := N 3-N 3*h*t+(h*t)^2
  let H := a*(g+t*(N 2-h*t))+(N 3-N 2*h*t)*w
  let L := a*(t*(N 3-h*t)+t^2)*D+(N 3-N 2*h*t)*(a*B+w*(B-A-h*B))
  let M := (N 2*A+D)*H+h*L
  let J := N 4*((N 2*B-A-h*B)*H-L+M)*a^2-N 4*(N 1-h)*x*(a*M-x*H)+
    E * H * (a * t - w) * (a * t + N 3 * w)
  let J₁ := N 4*(w*E+a*(N 1+A+h*B)-(N 1-h)*x)
  let P := N 2*(n*a-w)*(x*a-w)*(w+t*a)*w*H-N 4*w*(x-w)*(a*M-(x+w)*H)*(a+w)
  let P₁ := (n*a-w)*(x*a-w)*(w+t*a)+N 4*w*(x-w)*(a+w)
  let C := N 48*V*z*u*a^4*(N 1-u)*(N 1-h)^3*(N 1-t)^5*x^2*t*(N 1-(N 1-h)*x*z)
  J * P₁ + P * J₁ - C

end

def expression := form (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4)

set_option maxHeartbeats 2000000 in
-- Check all coefficients simultaneously in the kernel.
theorem checked : Mixed.test expression = true := by decide +kernel

end Test

end
end SPR.N8.Slope
