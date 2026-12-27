import SPR.N8.Bounds445.TerminalPass

/-!
# A kernel-computable lower estimate for a truncated cube root
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic


/-- A positive trial denominator. Accuracy affects only the cost of the search. -/
def next (x u : Nat) := (2*u+quot x (high u u))/3

def seed (x : Nat) :=
  if x < unit/64 then unit/4
  else if x < unit/4 then unit/2
  else unit

def trial (x : Nat) :=
  let f := next x
  let y := f (f (seed x))
  f (f y)+1

/-- The minimum has cube at most x even if the trial was inaccurate. -/
def cube (x : Nat) :=
  let u := trial x
  min unit (min u (quot x (high u u)))

def deficit (x : Nat) :=
  let u := unit-cube x
  high (high u u) u

end
end SPR.N8.Bounds445
