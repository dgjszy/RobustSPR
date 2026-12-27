import SPR.N9.Cross.Cone

/-!
# Exterior Hermite extrapolation for two distinct contacts
-/
namespace SPR.N9.Hermite66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

/- The weak roots r,s lie below u < v; the contacts m,p are above h > v.
Use H=h-v, a=m-h, b=p-m, d=v-u, e=u.  Expand
  (t-r)(t-s) = ((t-u)+(u-r)) ((t-v)+(v-s)).
j,k count the two extra constant factors, stripped off before each test. -/

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

/-- Value, slope and denominator of one summand, suppressing (t-v)²
from the denominator. The local coordinate is x=t-h. -/
def jet (i j k : ℕ) (V U T x : R) : R × R × R :=
  let w := T^i * U^(1-j) * V^(1-k)
  let J := V*U*T
  let L := N (2+k)*U*T + N (1+j)*V*T + (N 1-N i)*V*U
  (x*w*J, w*(J-x*L), V^2*U^3*T^2)

/-- The two Hermite differences after removing the positive denominators.
The short window uses zero in place of the upper bound. -/
def raw (i j k : ℕ) (short third : Bool) (H a b d e : R) : R :=
  let U := H+d
  let h := U+e
  let c := a+b
  let (X,P,A) := jet i j k (H+a) (U+a) (h+a) a
  let (Y,Q,C) := jet i j k (H+c) (U+c) (h+c) c
  let M := H*U^2*h
  let W := if short then N 0 else c*h^i*U^(1-j)*H^(1-k)*A*C
  let m := Y*A*(H+a)^2-X*C*(H+c)^2
  let p := P*C*(H+c)^2
  let q := Q*A*(H+a)^2
  if third then W*b^3+M*(H+c)*(b*(p+q)-N 2*m)
  else W*b^2-M*(m-b*p)

end

/-- Normalize by the smaller of H,a or half a for the short window. -/
inductive Chart where
  | near | far | narrow

def test (i j k : ℕ) (s : Chart) (t : Bool) : Expr :=
  let x := Expr.var 0
  let y := Expr.var 1
  let d := Expr.var 2
  let e := Expr.var 3
  match s with
  | .near => raw i j k false t (N 1+x) (N 1) y d e
  | .far => raw i j k false t (N 1) (N 1+x) y d e
  | .narrow => raw i j k true t (N 5*(N 1+y)+x) (N 2) (N 2*y) d e

/-- All tests needed for a single width power. -/
def Passed (i : ℕ) : Prop := ∀ j k : Fin 2, ∀ s t,
    Radix.check 4 (test i j k s t) = true

end
end SPR.N9.Hermite66
