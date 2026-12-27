import SPR.N9.Menu66.Positive

/-!
# The five possible ordinary powers are tested without dividing by the value at y
-/
namespace SPR.N9.Power66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def extra (big : Bool) (l : R) := if big then N 1 else N 4*l*(N 1-l)

def clear (big : Bool) (j : ℕ) (h l d t : R) :=
  let u := (N 1-l)*(N 2-l)
  let a := h*u-l*(N 1-h)
  let m := (N 1-h)*u
  let D := N 2-l*h
  let f := d*(N 1-l*h)
  let y := h*(D-f)
  let b := y*(N 1-t)+D*t
  let c := (N 5*a+(N 2-N j)*N 5*m*(N 1-t)-N 3*m*t)*D -
    N 5*f*(N 1-t)*(N 1-h)*(N 1-l)
  N 10*(N 1-l)*m*b^j*D^(4-j)*(N 1-t+l*t)-extra big l*(D-y)*y*b*c

end

def source (big : Bool) (j : ℕ) :=
  clear big j (.var 0 : Expr) (.var 1) (.var 2) (.var 3)

def stretched (big : Bool) (j : ℕ) :=
  let h := (changeAt 0 (N 5*(.var 0 : Expr)) (N 7) (source big j)).top
  let x : Expr := .var 1
  (changeAt 1 (if big then N 1+x else x) (N 2) h).top

def test (big : Bool) (j : ℕ) :=
  project 4 (pad (pad (pad (stretched big j) 0 10) 1 11) 2 5)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
-- The degree in the last coordinate is kept exact.
theorem checks (big : Bool) (j : ℕ) (hj : j ≤ 4) : Good (test big j) := by
  cases big <;> interval_cases j <;> exact Radix.sound (n := 4) (by decide +kernel)

end
end SPR.N9.Power66
