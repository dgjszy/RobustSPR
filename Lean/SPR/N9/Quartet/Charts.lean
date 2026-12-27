import SPR.N9.Cross.Cone

/-!
# Three low-dimensional integer tests for the final square
-/

namespace SPR.N9.Quartet

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

namespace Seal


open Cross.Split

section

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def far (m g y : R) :=
  let p := m + N 1
  let q := g + y
  let a := g + N 2 * y
  let A := N 1 + a
  let D := N 2 * (N 1 + q)
  N 8 * A ^ 2 * p * (N 3 * A * ((m - p * g) * D + a * p * q * g) + N 3 * m * D + N 2 * p * g * D) -
    N 3 * D * ((p * g + N 5 * m) * A - m) ^ 2

def near (m G Y : R) :=
  let p := m + N 1
  let q := G + Y
  let a := G + N 2 * Y
  let B := p + a
  let W := N 8 + N 17 * q
  let D := N 8 * B ^ 2 * (B * ((m - G) * m * W + N 8 * a * p * q * G) + m ^ 2 * p * W) -
    m * W * ((G + N 5 * m) * B - m * p) ^ 2
  (p + q) * D + N 4 * m ^ 3 * W * B ^ 2 * G * (N 4 * p + (N 8 - m) * q - N 4 * p * G)

end

def m : Expr := .var 0
def g : Expr := .var 1
def y : Expr := .var 2
def e₁ := far m g y
def e₂ := near m g y

def chart (e n d : Expr) := (changeAt 0 n d e).top
def target (e n d : Expr) := (changeAt 1 n d e).top

def big := chart (target e₁ ((N 1 + y) * g) ((m ^ 2 - N 1) * (N 1 + g))) (m + N 2) (N 1)
def early := chart (target e₂ (m * g) (N 1 + g)) (N 2 * m) (N 1 + m)
def late := chart (target e₂ (m + g) (N 1)) (N 2 + N 14 * m) (N 7 + N 7 * m) * (N 1 + g)

theorem big_check : Radix.check 3 big = true := by decide +kernel
theorem early_check : Radix.check 3 early = true := by decide +kernel
theorem late_check : Radix.check 3 late = true := by decide +kernel

end Seal

end
end SPR.N9.Quartet

