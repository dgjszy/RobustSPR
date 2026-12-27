import SPR.N8.Dyadic.Arithmetic

/-!
# Integer coordinates and empty-cell tests
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic

/-- Paired letters denote lower and upper endpoints. The last coordinates
also store the one-sided bounds on Z, H, K, κ and V. -/
structure Cell where
  p : Nat
  P : Nat
  e : Nat
  E : Nat
  u : Nat
  U : Nat
  s : Nat
  S : Nat
  x : Nat
  X : Nat
  i : Nat
  I : Nat
  m : Nat
  M : Nat
  q : Nat
  Q : Nat
  c : Nat
  C : Nat
  z : Nat
  h : Nat
  k : Nat
  n : Nat
  N : Nat
  L : Nat
  d : Nat
  D : Nat
  T : Nat

/-- Initial unit cube with the first-root bound q ≤ 1/2. -/
def initial : Cell where
  p := 0
  P := unit
  e := 0
  E := unit
  u := 0
  U := unit
  s := 0
  S := unit
  x := 0
  X := unit
  i := 0
  I := unit
  m := 0
  M := unit
  q := 0
  Q := half
  c := 0
  C := unit
  z := 0
  h := 0
  k := 0
  n := 0
  N := unit
  L := unit
  d := 0
  D := unit
  T := unit

/-- Each endpoint contraction is ignored at run time unless a subsequent
bound or a comparison actually uses it. -/
def Cell.dead (b : Cell) : Bool :=
  b.q > b.Q || b.z ≥ unit || b.s > b.S || b.m > b.M || b.x ≥ b.D ||
  b.i > b.I || b.p > b.P || b.e > b.E || b.u > b.U || b.c > b.C ||
  b.n ≥ b.L || b.k ≥ b.M || b.d ≥ b.T || b.h ≥ b.M || b.x > b.X

end
end SPR.N8.Bounds566
