import SPR.N9.Narrow.Closed

/-!
# A single polynomial for the two branches of the lower gain test
-/
namespace SPR.N9.LowJet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

/-- The price difference multiplied by 5 H (p + x)² F. -/
def raw (T L p x m r : R) :=
  let I := p + N 1
  let E := p ^ 2 + N 2 * p + x
  let J := (p + x) * I
  let H := N 1 + x + x ^ 2
  let S := p * (H + x ^ 3) + x * r * H
  let F := p * J + E * T
  let Z := p * (E * T - J * L)
  let A := E * I * p * (N 1 - x) * (p + L)
  N 5 * E * S * (Z + r * F) * (T + p) -
    N 6 * (p + r) * (T - L) * H * ((p + x) ^ 2 * (p + r) * F + (p + x) * A * m)
end

def subAt (i : ℕ) (a b e : Expr) := (Split.changeAt i a b e).top

def base (r : ℕ) :=
  subAt 5 (N r) (N 4) (raw (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))

def cap (upper : Bool) (r : ℕ) :=
  let T := Expr.var 0
  let L := Expr.var 1
  let p := Expr.var 2
  let x := Expr.var 3
  if upper then subAt 4 (N 1) (N 1) (base r)
  else subAt 4 (T * (p + x)) ((p + N 1) * (p + x * L)) (base r)

def blend (upper : Bool) (r : ℕ) :=
  let y := Expr.var 0
  let L := Expr.var 1
  let p := Expr.var 2
  let x := Expr.var 3
  let F := (p + N 1) * (p + x * L)
  let D := p + x
  if upper then subAt 0 (F * x * (N 1 - y) + D * (p + x * L) * y) (D * x) (cap upper r)
  else subAt 0 (L * D * (N 1 - y) + F * y) D (cap upper r)

def cell (upper wide : Bool) (r : ℕ) :=
  let L := Expr.var 1
  let p := Expr.var 2
  let x := Expr.var 3
  let e := blend upper r
  if wide then subAt 2 (N 3 * p) (N 2) (subAt 1 (N 3 + N 5 * L) (N 8) e)
  else subAt 2 (x + (N 12 - x) * p) (N 8) e

def verify (upper wide : Bool) (r : ℕ) :=
  Radix.check 4 (turn 3 (turn 2 (turn 1 (turn 0 (cell upper wide r)))))
end
end SPR.N9.LowJet
