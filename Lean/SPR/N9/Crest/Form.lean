import SPR.N9.LowJet.Transfer

/-!
# Three integer signs for the common reciprocal bound
-/
namespace SPR.N9.Crest
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet
section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def budget (high : Bool) (p q b : R) :=
  let J := N 1 + N 2 * q + p * q
  let I := (N 1 + q) ^ 2
  let d := (N 1 + N 2 * q) * (if high then N 2 else N 1 + b)
  let D := b * d + (if high then q else N 2 * b * q)
  let A := p * d + D
  let V := q * d + D
  d * J * (p + b) * V - I * A * D

def triangle (p q b : R) :=
  let J := N 1 + N 2 * q + p * q
  let I := (N 1 + q) ^ 2
  let d := (N 1 + N 2 * q) * (N 1 + b)
  let D := b * d + N 2 * b * q
  let A := p * d + D
  let V := q * d + D
  let F := J * (p + b) * V + p * I * A
  let Z := p * budget false p q b
  let C := p * F + (q - p) * J * (p + b) * A
  N 2 * (Z + b * d * F) * C + F * (N 2 * Z + b * d * F) - d * C * F
end

def start (i : ℕ) :=
  let p : Expr := .var 0
  let q := p + .var 1
  let b : Expr := .var 2
  if i = 2 then triangle p q b else budget (i == 1) p q b

def cell (i : ℕ) :=
  let p : Expr := .var 0
  let x : Expr := .var 1
  let y : Expr := .var 2
  let J := N 1 + N 2 * (p + x) + p * (p + x)
  if i = 2 then
    subAt 2 (N 2 * x + (J - N 2 * x) * y) (N 2 * J) (start i)
  else subAt 2 ((if i = 1 then N 1 else N 0) + y) (N 2) (start i)

def check (i : ℕ) := Radix.check 3 (turn 2 (cell i))

end
end SPR.N9.Crest
