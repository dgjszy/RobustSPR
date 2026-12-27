import SPR.N9.Neg66.Either

/-!
# One homogeneous inequality for the two gain endpoints and both q ranges
-/
namespace SPR.N9.Menu66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

/-- Four physical ratios. The late gain is A*L/B, the two distances
are x/L and y/n, the pole i is I/r. -/
structure Point (R : Type) where
  q : R
  r : R
  I : R
  x : R
  y : R
  L : R
  n : R
  A : R
  B : R
  Q : R
  D : R
  slack : R

namespace Point
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
variable (P : Point R)

def X :=
  let a := P.A
  let b := P.B
  let cap := N 9*b*((P.r-N 2*P.I)*b+a*((N 2*P.q-N 1)*P.L-P.q*P.x)*P.r)
    -N 4*a^2*P.x^2*P.r
  let debt := (P.q*P.L-P.x)*(P.n+P.y)+P.y*(N 1-P.q)*(P.L-P.x)
  cap*(N 1-P.q)*(P.L-P.x)*P.n^3 +
    N 9*b*(a*P.L*P.q*P.r-P.I*b)*(P.n+P.y)^2*debt

def K (j : Bool) :=
  let v := P.n^3*(P.L-P.x)
  let h := N 27*P.B^2*(P.q+P.q^2-N 1+P.slack) +
    N 4*P.A*P.x*(N 3*P.B+P.A*P.x)
  let cost := if j then
    N 27*P.A*P.B*P.L*(P.x*P.n+P.y*(P.L+P.q*P.x))*(P.r*P.n+P.I*P.y)*
      (N 9*P.B*P.n+P.A*(P.L-P.x)*(N 36*P.n+N 52*P.y))
    else N 216*P.q*P.r*P.B^3*v
  N 4*P.r*v*P.A*P.L*h+cost

def main (j : Bool) := N 12*P.r*P.D*P.B*P.X-P.Q*P.K j*(N 1-P.q)

end Point

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def chart (big high : Bool) (q s z b : R) : Point R :=
  let r := N 1+q
  let c := N 2*r-z
  let i := q*(N 1-q)*z
  let n := if big then N 1 else N 2*r*(N 1-q)
  let x := if big then q*s else q*c*s
  let y := if big then b else q*c*(N 1-s)*b
  let l := if big then N 1 else n+x
  let A := if high then r*n+N 3*y*i else (N 1-q)*z
  let B := if high then r*(n+N 3*y*q)*l+x*(q*r-i)*n else r*l
  let Q := if big then N 2*q*r*(N 1-s)*(N 1+b)-z*q*(N 1-x)*(N 1+b)-
    N 4*(N 1-q)*r*(N 1-x)*b else (N 1-q)*c*(N 1-s)*(N 1-b)
  let D := if big then N 2*q*r*(N 1+b) else l
  ⟨q,r,i,x,y,l,n,A,B,Q,D,if big then (N 1-q)^4 else N 0⟩

end

end
end SPR.N9.Menu66
