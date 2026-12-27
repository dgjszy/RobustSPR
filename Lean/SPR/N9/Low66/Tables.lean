import SPR.N9.Low66.Read

/-!
# Two small pole tests after retaining the actual cubic coefficient
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

section
variable {A : Type} [Add A] [Sub A] [Mul A] [Pow A ℕ] [NatCast A]

def num (q u : A) := q*(N 1+q)^2*(N 1-u)
def early (q u : A) := q*(N 1-q)*u
def den (q u : A) :=
  (N 1+q-N 3*early q u)*(N 1-q)*(N 1+q-q*u)+num q u

def test (b : Bool) (q u : A) :=
  let h := N 1+q
  let i := early q u
  let y := num q u
  let d := den q u
  let z := i*d+y*h
  if b then N 3*q*h^2*d-z*h-i*(N 3*h^2*d+N 2*z)
  else N 2*q*h*d^2-h*(N 2*i*d^2+y*z)-N 2*q*y*z

end

def source (b : Bool) := test b (.var 0 : Expr) (.var 1)
def stretched (b : Bool) :=
  let x : Expr := .var 0
  (changeAt 0 (if b then N 2+N 3*x else N 2*x) (N 5) (source b)).top

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
-- The division at q=2/5 includes equality in both tests.
theorem tables (b : Bool) : Good (project 2 (pad (pad (stretched b) 0 14) 1 7)) := by
  cases b <;> exact Radix.sound (n := 2) (by decide +kernel)

end
end SPR.N9.Low66
