import SPR.N9.Short66.Cube

/-!
# A polynomial test for the small-v endpoint bound
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

inductive Zone where
  | seven | six

def rank : Zone → ℕ
  | .seven => 7
  | .six => 6

def loss : Zone → ℕ
  | .seven => 2
  | .six => 3

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def mix (z k v : R) (a b c d e f g h i j l m : ℕ) :=
  let u := N 9-N 8*v
  let w := N 8*v
  let line (p q r s : ℕ) :=
    (N 1-k)*(N p*u+N q*w)+k*(N r*u+N s*w)
  (N 1-z)^2*line a b c d + N 2*z*(N 1-z)*line e f g h + z^2*line i j l m

/-- 9000 times the nonnegative multiplier on the c constraint. -/
def multiplier (s : Zone) (t : Bool) (z k v : R) :=
  match s, t with
  | .seven, true => mix z k v 0 0 0 0 188 0 403 0 945 0 22 0
  | .seven, false => mix z k v 151 0 0 0 447 240 520 0 918 439 145 0
  | .six, true => mix z k v 0 0 0 0 754 0 0 0 977 0 0 0
  | .six, false => mix z k v 281 0 0 0 876 0 0 0 1061 0 0 0

/-- Clearing the three distinct denominators before the change to the orthant. -/
def raw (s : Zone) (t : Bool) (l y z k v : R) :=
  let m := N (rank s)
  let h := l*z
  let p := h*k
  let u := h-p
  let D := m*(N 2*m-N 5*l)
  let Y := N 5*(m+y*(m-N 5*l))
  let J := N 5*m*(Y+D*v)*(N 2+v*u)
  let C := (l-h)*J-(N 5*D-m*Y)*(N 2*m-N 5*u)
  let a := D-Y*p
  let b := D*(N 1+N 3*v*p)
  let K := b^2*u^2+N 4*a*b*u*p
  let Z := (b+v*a)^2*(N 2+v*h)^4
  let A := a^2*p*l
  let L := Y^2*(N 10*D^2-N (loss s)*Y^2*l^2)
  let P := N 4*(N 1+v)^4
  let U := N 40*P*(N 1+N 3*v*p)^2
  let V := if t then Z-P*K else N 0
  let F := J*(N 4*L*P*(N 1+N 3*v*p)^2-N 10*P*D^2*(K+N 4*A)) -
    N 10*v*D^2*C*(N 4*P*A+V)
  N 9000*F - multiplier s t z k v * C*D^4*U

end

end
end SPR.N9.Short66
