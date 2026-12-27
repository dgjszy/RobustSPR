import SPR.N9.LowJet.Transfer

/-!
# Three polynomial signs on the closed upper half of the chart
-/
namespace SPR.N9.Quiet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def det (p b h r I k Z W C V f : R) :=
  let u := (C - V) * (Z - W + (b + h) * f) + b * h * f ^ 2 - (W - V) * f
  let d := (C - Z) * f
  let n := k * (Z + r * f)
  let g := N 4 * I ^ 2 * (p + r) * (C + r * f) + k * W
  u * n - d * g

def raw (mode : ℕ) (p q b h : R) :=
  let I := N 1 + q
  let J := N 1 + N 2 * q + p * q
  let U := q + b
  let A := p * I ^ 2 + J * U
  let D := (q + h) ^ 2
  let f := U * A * D
  let z := p * (A * D - I ^ 3 * (p + b) * q)
  let v := p * I ^ 3 * (p + b) * b * h
  let C := p * f + (q - p) * (z + b * A * D)
  let V := (q - p) * v
  let r := if mode = 1 then N 0 else b
  let k := if mode = 1 then J * (N 3 * q + N 2 * p) else N 4 * J * (q + b)
  if mode = 0 then z - v else det p b h r I k (U * z) (U * v) C V f
end

def start (m : ℕ) :=
  raw m (.var 0 : Expr) (.var 0 + .var 1) (.var 2) (.var 3)

def cell (m : ℕ) :=
  subAt 3 (N 1 + .var 3) (N 2) (subAt 2 (.var 2 * .var 3) (N 1) (start m))

def check (m : ℕ) := Radix.check 4 (turn 3 (turn 2 (cell m)))

set_option maxRecDepth 90000

theorem check_zero : check 0 = true := by decide +kernel
theorem check_left : check 1 = true := by decide +kernel
theorem check_right : check 2 = true := by decide +kernel
end
end SPR.N9.Quiet
