import SPR.N8.Dyadic.Arithmetic

/-!
# Fixed-point state for the direct 56 ending after two fourth-cell contacts
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic


/-- A quotient with a known upper bound at a potentially zero lower denominator. -/
def bound (a b limit : Nat) := if b == 0 then limit else min limit (quoHi a b)

def sqL (a : Nat) := down a a
def sqH (a : Nat) := high a a

/-- Dyadic enclosures for the common multiplicative allowance and its reciprocal. -/
def keep := unit - unit / 10000000
def slack := unit + unit / 1000000

/-- Evaluate x+(1-x)y without using the two endpoints of x independently. -/
def mixL (x y : Nat) := unit - high (unit-x) (unit-y)
def mixH (x y : Nat) := unit - down (unit-x) (unit-y)

/-- The first six pairs are the subdivision axes i, b, δ, J, H and [ξ]₊.
The remaining pairs are T, r, λ, χ, z, M, n, V, k and [U]₊.
The flag distinguishes nonnegative from nonpositive U, including equality on both sides.
The last four bounds refer to w, w/b, F and the displacement bF. -/
structure Cell where
  pos : Bool
  i : Nat
  I : Nat
  b : Nat
  B : Nat
  d : Nat
  D : Nat
  j : Nat
  J : Nat
  h : Nat
  H : Nat
  x : Nat
  X : Nat
  t : Nat
  T : Nat
  r : Nat
  R : Nat
  l : Nat
  L : Nat
  q : Nat
  Q : Nat
  z : Nat
  Z : Nat
  m : Nat
  M : Nat
  n : Nat
  N : Nat
  v : Nat
  V : Nat
  k : Nat
  K : Nat
  u : Nat
  U : Nat
  w : Nat
  f : Nat
  cost : Nat
  wide : Nat

/-- Initial enclosures, before any subdivisions. -/
def initial (pos : Bool) : Cell where
  pos := pos
  i := unit / 1000
  I := unit
  b := 0
  B := unit
  d := 0
  D := unit
  j := 0
  J := unit
  h := 0
  H := unit
  x := 0
  X := if pos then unit else 0
  t := 0
  T := unit
  r := 0
  R := slack
  l := 0
  L := slack
  q := 0
  Q := 200 * unit
  z := 0
  Z := half
  m := 0
  M := unit
  n := 0
  N := unit
  v := 0
  V := 25 * unit
  k := 0
  K := unit
  u := 0
  U := unit
  w := half
  f := unit
  cost := 2 * unit
  wide := 2 * unit

/-- Failure of an endpoint comparison. Some open interval endpoints
can be eliminated as soon as equality is reached. -/
def Cell.dead (b : Cell) : Bool :=
  b.x > b.X || b.l > b.L || b.i > b.I || b.b > b.B || b.h > b.H || b.d > b.D ||
  b.t > b.T || b.j > b.J || b.m > b.M || b.n > b.N || b.u > b.U || b.v > b.V ||
  b.k > b.K || b.r > b.R || b.z > b.Z || b.q > b.Q || b.m ≥ unit || b.i ≥ unit ||
  b.d ≥ unit || b.B == 0 || b.J == 0 || b.T == 0 || b.Z == 0 || b.K == 0 ||
  b.L == 0 || b.H == 0 || b.wide == 0

end
end SPR.N8.Bounds445
