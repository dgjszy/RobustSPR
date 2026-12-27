import SPR.N8.Small33.Coefficients

/-!
# Cleared prices in the two short ranges
-/

namespace SPR.N8.Fee33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


section
variable {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ] [OfNat R 1] [OfNat R 4]

/-- Write the candidate H as T/K, from the lower endpoint towards 1. -/
def coords (high : Bool) (z D w : R) : R × R :=
  let n := 1 + z
  let C := z + D
  let K := if high then 1 - D else 4 * n + C
  let J := if high then n * D else 4 * n * (1 - z) - C ^ 2
  (J + (K - J) * w, K)

/-- Use either denominator of the minimum and retain the quarter square. -/
def small (high first : Bool) (z D w : R) : R :=
  let n := 1 + z
  let C := z + D
  let δ := n + D
  let a := coords high z D w
  let T := a.1
  let K := a.2
  let A := 4 * C ^ 2 * K ^ 2 + (K - T) ^ 2
  let P := if first then δ * K else n * (K + D * (z * K + T))
  4 * T * (1 - D) * A * δ * C - (4 * C ^ 2 * K ^ 2 * C * δ + (K - T) ^ 2 * (z - D) ^ 2) * P

/-- On z+2D < 8/9 only the constant denominator remains to be tested. -/
def large [OfNat R 8] [OfNat R 9] (z v w : R) : R :=
  let D := (8 - 9 * z) * v
  let n := 1 + z
  let C := z + D
  let a := coords false z D w
  let T := a.1
  let K := a.2
  let A := 4 * C ^ 2 * K ^ 2 + (K - T) ^ 2
  (1 - D) * A * T - 4 * z * D * K ^ 3 * (n + D)
end

def smallRow (a b : Bool) : Expr := small a b (.var 0) (.var 1) (.var 2)
def largeRow : Expr := large (.var 0) (.var 1) (.var 2)
open Small33 (unit)

def window (a : Bool) : Region :=
  ⟨⟨0, 1, 3⟩, if a then ⟨16, 21, 56⟩ else ⟨0, 2, 7⟩, unit, unit⟩
def triangle : Region := ⟨⟨3, 8, 9⟩, ⟨0, 1, 18⟩, unit, unit⟩

end
end SPR.N8.Fee33
