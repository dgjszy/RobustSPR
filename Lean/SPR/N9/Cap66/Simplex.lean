import SPR.N9.Cap66.Base

/-!
# The finite end of the origin estimate on a simplex and a segment
-/
namespace SPR.N9.Cap66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def simplex (d p c n v : R) :=
  N 36*d^2*(N 4*d^5+N 5*c*((N 2*n+c)*d+v*n^2)*(d+p)^2)*(N 1+v)^4 -
    N 5*c*v*(N 3*d+v*(N 4*d-(p+c+n)))^2*(N 2*d+v*(n+p))^4

end

def simplexExpr :=
  let p : Expr := .var 1
  let c : Expr := .var 2
  let n : Expr := .var 3
  let d := N 25*(N 1+p+c+n)
  d^7*simplex d (N 21*p) (N 21*c) (N 21*n) (.var 0)

def compactExpr := (changeAt 0 (N 7*(.var 0 : Expr)) (N 6) simplexExpr).top

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem simplex_check : Good (project 1 compactExpr) :=
  Radix.sound (n := 4) (by decide +kernel)

end
end SPR.N9.Cap66
