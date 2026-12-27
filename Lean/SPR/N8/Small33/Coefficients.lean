import SPR.N8.Panels.Formulas
import SPR.N8.Certificate.Project

/-!
# Cleared expressions for finite and constant comparisons
-/

namespace SPR.N8.Small33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


section

variable {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ] [OfNat R 1] [OfNat R 2]

/-- The two admissible numerator-denominator pairs for the slope price. -/
def prices (first : Bool) (n m : R) : R × R :=
  if first then (n, 1) else (n * (n + m) + m, n + n * m + m ^ 2)

/-- The polynomial form of the necessary inequality.
The angular lower bound is l / (l + h). -/
def excess (C U w m l h A B : R) : R :=
  let z := C * U
  let n := 1 + z
  let E := z + m
  let b := U * (1 + C) * B
  let D₁ := z * (l + h) * b + l * m * A
  let D₂ := n * (n * (n + m) + m) * E * (l + h)
  let J := (1 - U * w) * U * (1 + C) * ((n + m) ^ 2 - m) * (z * (l + h) + m * h)
  (z * (1 + w) + U * w * m - C) * D₁ * D₂ + C * ((l * A - h * b) * E * D₂ - D₁ * J)

def finite [OfNat R 7] [OfNat R 10] (first : Bool) (C U w m : R) : R :=
  let ab := prices first (1 + C * U) m
  excess C U w m 10 (7 * w) ab.1 ab.2

/-- Coefficients in the constant case, before choosing one of the two endpoints. -/
def residual (C U m O A B : R) : R :=
  let z := C * U
  let n := 1 + z
  let E := z + m
  let f := n ^ 2 + n + 1
  n * f * E * (O - 1) * A * (C + m) - f * E * O * z * B * (C - z) -
    O ^ 2 * z ^ 3 * B * (n + 2) - m * (O - 1) * O * n * (n + 2) * z * A

def flat (first upper : Bool) (C U m : R) : R :=
  let n := 1 + C * U
  let ab := prices first n m
  residual C U m (if upper then n * (1 + C) else 1 + C) ab.1 ab.2

end

def finiteRow (a : Bool) : Expr := finite a (.var 0) (.var 1) (.var 2) (.var 3)
def flatRow (a b : Bool) : Expr := flat a b (.var 0) (.var 1) (.var 2)

def unit : Span := ⟨0, 1, 1⟩
def cube : Region := ⟨unit, unit, unit, unit⟩
def left : Region := ⟨unit, ⟨0, 2, 5⟩, unit, unit⟩
def right : Region := ⟨unit, ⟨2, 5, 5⟩, unit, unit⟩

end
end SPR.N8.Small33
