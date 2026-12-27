import SPR.N8.Certificate.Project

/-!
# Eight groups of necessary strict tests

The variable order is α, u, k, w. A model must have a strictly negative
value in each group. The right moving probe uses the four coefficients
of a cubic obtained by a linear fractional substitution.
-/

namespace SPR.N8.Infinity.Tests

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

scoped instance : Add Expr := ⟨Expr.add⟩
scoped instance : Sub Expr := ⟨Expr.sub⟩
scoped instance : Mul Expr := ⟨Expr.mul⟩
scoped instance : Pow Expr ℕ := ⟨Expr.pow⟩
scoped instance (n : ℕ) : OfNat Expr n := ⟨Expr.natCast n⟩

def a := Expr.var 0
def u := Expr.var 1
def k := Expr.var 2
def w := Expr.var 3
def j := u*w^2
def m := 2-a
def d := 2-w

/-- Fixed left price with scale b. -/
def left (s b : Expr) :=
  (s - 1) * (1 - a) * (s * k + 1) * (k + b) * (s * k + j) ^ 4 -
    (s - a) ^ 2 * (s - u) ^ 2 * (s * k + b) ^ 2 * k * (k + j) ^ 3

/-- Fixed right price after the zero test. -/
def right (s : Expr) :=
  let v := k^2*(1-a)
  s * (s - 1) * (1 - j) * (s - j) * (s + k) * (1 + a * k) * (v * (1 + k) - (k + j) ^ 3) - v *
      (s - w) ^ 4

/-- Trilinear expansion with the common denominator d in all slots. -/
def slot (x y z : Expr) :=
  (1 - j) * (d - j * x) * (d + k * y) * (1 + a * k) * d - 4 * x * (d - w * y) * (d - w * z)

def r₀ := slot 1 1 1
def r₁ := slot d 1 1 + slot 1 d 1 + slot 1 1 d
def r₂ := slot d d 1 + slot d 1 d + slot 1 d d
def r₃ := slot d d d

/-- Test from the third coefficient. -/
def cubic (e : Expr) :=
  w ^ 4 - ((2 * (1 + a) * k + (2 + 2 * e) * w) * (4 * j + 6 * w) * j ^ 2 + 8 * j ^ 3 * (1 - w)+
    a ^ 2 * k ^ 4 + (1 + 4 * a + a ^ 2) * k ^ 2 * (w ^ 2 + 2 * j * w) + 4 * (e - 1) * a * (1 +
      a) * k ^ 3 * w)

/-- Test from the first coefficient. -/
def price (b : Expr) := (3*j+2*((1+a)*k+b))*j^2

def cost := a*k^2
def moving := (m*k+1)*(m*k+j)^4
def gain := 4*(m-u)^2*k*(k+j)^3

/-- D distinguishes the two possible lower bounds in either sign. -/
def linear (neg : Bool) : List Expr :=
  if neg then [cost - price (1 + 2 * w ^ 2),cost - price (3 * w)]
  else [cost - price (1 + w ^ 2),(2 * k + 12 * j) * cost - 3 * k * price (1 + w ^ 2)]

/-- L keeps both alternatives when the mixed term is nonpositive. -/
def adaptive (neg : Bool) : List Expr :=
  if neg then [moving - gain * (k * m ^ 2),moving - gain * w]
  else [moving * (k + w) - gain * (m * k + w) ^ 2]

/-- Labels in the two finite subdivisions. -/
inductive Label
  | C | D | L | J | M | I | U | R
  deriving Repr

/-- Each label selects a conjunction of nonnegativity checks. -/
def group (neg : Bool) : Label → List Expr
  | .C => [cubic (if neg then 2 else 1)]
  | .D => linear neg
  | .L => adaptive neg
  | .J => [left 2 w]
  | .M => [left 4 (w^2),left 4 w]
  | .I => [right 8]
  | .U => [right 4]
  | .R => [r₀,r₁,r₂,r₃]

/-- Passing a label test on a box. -/
def good (neg : Bool) (q : Region) (l : Label) : Bool :=
  (group neg l).all (checked q)

/-- Domain after the small parameter estimates. -/
def domain : Region := ⟨⟨0,1,1⟩,⟨0,2,3⟩,⟨0,3,1⟩,⟨1,10,10⟩⟩

theorem good_spec {neg : Bool} {q : Region} {z : Input} (h : Inside q z)
    {l : Label} (hg : good neg q l = true) :
    ∀ e ∈ group neg l, 0 ≤ value z.vec e :=
  fun _ he ↦ checked_spec h (List.all_eq_true.mp hg _ he)

end SPR.N8.Infinity.Tests
