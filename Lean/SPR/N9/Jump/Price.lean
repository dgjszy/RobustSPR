import SPR.N9.LowJet.Transfer

/-!
# Polynomial estimates for the two price endpoints and one angular endpoint
-/
namespace SPR.N9.Jump
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def price (p b e l Z C F r : R) :=
  let I := p + N 1
  let G := (I + l) * (N 1 - l)
  let X := p * (N 1 - l)
  let Y := p + l
  let D := X ^ 2 + X * Y + Y ^ 2
  let M := p * G * D + (I + l) * Y ^ 3
  (Z + F * r) * (M + G * r * D) * (N 12 * p + N 6) * (N 2 * p + b) -
    (C + r * F) * (p + r) * D * I * (N 8 * p + N 19) * (p - e)

def slope (p b e Z C F : R) :=
  (N 40 * p - N 9) * (p + (b + e)) * (N 2 * C + F) * (b * F + Z) -
    N 30 * (N 2 * p + N 1) * ((p + b) ^ 2 - p * e) * (C - Z) * F

def formula (a : Bool) (p b e l r : R) :=
  let I := p + N 1
  let L := b + e
  let J := p + L
  let H := J * I
  let T := (I + l) * (p + b) * (J + l * (N 1 - L))
  let F := p * H + T
  let Z := p * (T - L * H)
  let C := p * F + l * (I + l) * (p + b) * H
  if a then slope p b e Z C F else price p b e l Z C F r
end

def start (a : Bool) (n : ℕ) :=
  subAt 4 (N n * .var 1) (N 2) (formula a (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

def span (a : Bool) (n : ℕ) :=
  subAt 2 ((N 1 - .var 1) * .var 2) (N 1) (start a n)

def stretch (a : Bool) (n : ℕ) :=
  subAt 0 (N 2 * .var 0 + N 3) (N 2) (subAt 1 (.var 1) (N 2) (span a n))

def check (a : Bool) (n : ℕ) :=
  Radix.check 4 (turn 3 (turn 2 (turn 1 (stretch a n))) * (N 1 + .var 3) ^ 5)

set_option maxRecDepth 90000

theorem left : check false 0 = true := by decide +kernel
theorem right : check false 1 = true := by decide +kernel
theorem angular : check true 0 = true := by decide +kernel
end
end SPR.N9.Jump
