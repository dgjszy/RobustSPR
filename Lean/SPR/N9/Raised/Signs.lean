import SPR.N9.LowJet.Transfer

/-!
# Finite differences at the origin give weights for the raised branch
-/
namespace SPR.N9.Raised
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet
section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

/-- A, F and C are doubled and Z is quadrupled. -/
def entry (high right : Bool) (i : ℕ) (p q b u : R) :=
  let I := N 1 + q
  let J := N 1 + N 2 * q + p * q
  let d := N 1 + N 2 * q
  let w := N 1 + q * u
  let k := if high then N 1 else N 2 * b
  let h := if high then N 2 * b else N 1
  let A := N 2 * (p + b) * d + k * q * u
  let V := N 2 * (q + b) * d + k * q * u
  let F := p * I ^ 2 * A + J * (p + b) * V
  let C := p * F + J * (q - p) * (p + b) * A
  let Z := p * (N 2 * F * d - I ^ 2 * A ^ 2)
  let r := if right then b else N 0
  let D := if right then N 1 else p ^ 2 + p * q + q ^ 2
  let B := if right then q + b else D * q + p ^ 3
  if i = 0 then Z
  else if i = 1 then
    w * (C * (Z + (N 2 * b + h) * F * d) + b * h * F ^ 2 * d) -
      I * F * (N 2 * C * d - Z)
  else J * B * (Z + N 2 * r * F * d) - N 2 * w * I * D * (p + r) * (C + r * F) * d

def diff (high right : Bool) (i : ℕ) (p q b u : R) :=
  let f := entry high right
  let v := f 1 p q b u
  let v₀ := f 1 p q b (N 0)
  let a := f 2 p q b u
  let a₀ := f 2 p q b (N 0)
  if i = 0 then f 0 p q b u
  else if i = 1 then N 1024 * (v - v₀) - p * u
  else if i = 2 then a₀ - a
  else a₀ * v - v₀ * a
end

def cell (high right : Bool) (i : ℕ) :=
  let e := diff high right i (.var 0 : Expr) (.var 0 + .var 1) (.var 2) (.var 3)
  let I := N 1 + (.var 0 + .var 1 : Expr)
  let y := Expr.var 2
  if high then subAt 2 (N 1 + y) (N 2) e
  else subAt 2 (N 1 + (.var 0 + .var 1) * y) (N 2 * I) e

def check (h r : Bool) (i : ℕ) := Radix.check 4 (turn 3 (turn 2 (cell h r i)))
end
end SPR.N9.Raised
