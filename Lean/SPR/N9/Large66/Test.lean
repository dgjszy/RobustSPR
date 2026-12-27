import SPR.N9.Short66.Sound

/-!
# A single closed cube covering both reciprocal endpoint tests
-/
namespace SPR.N9.Large66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def table (z l s x J B : R) :=
  let D := N 1+z
  let M := D+z^2
  let lhs := N 4*M^2*B^2 - N 4*M*D*z*J*l*B - N 2*M*(z*J*l)^2
  let rhs := (N 1-s)*B^4*(N 9*l-s*x)^2
  let f := (N 9*B+z*J*x)*(N 9*B+J*x)*(N 9*l+(N 2-s)*x)
  (N 9+x)^4*(N 81*J^2*lhs-D^2*rhs) - D^2*s*f^2

def tab (z l s u t : R) :=
  let D := N 1+z
  let B := (N 1-t)*N 5*(D+z^2)+t*D*(N 14-N 5*l)
  table z l s (N 8*u) (N 5*D) B

end

def entry := tab (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
-- Project the five independent coordinates before testing all coefficients.
theorem check : Good (project 5 entry) := Radix.sound (n := 5) (by decide +kernel)

end
end SPR.N9.Large66
