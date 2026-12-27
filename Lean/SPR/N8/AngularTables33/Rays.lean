import SPR.N8.AngularTables33.Index

/-!
# Clearing the secant margin along rays from the double endpoint
-/

namespace SPR.N8.AngularTables33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


section
variable {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ] [OfNat R 1] [OfNat R 2]
  [OfNat R 4] [OfNat R 8] [OfNat R 12] [OfNat R 13]

/-- Use W = 24w. Both angular coefficients have been multiplied by 576. -/
def ray (a : Bool) (C U W m : R) : R :=
  let z := C * U
  let n := 1 + z
  let p := Small33.prices a n m
  let l := 8 * 12 ^ 2 + 4 * 12 * W
  let h := W * (4 * 12 + W)
  let E := z + m
  let b := U * (1 + C) * p.2
  let D₁ := z * (l + h) * b + l * m * p.1
  let D₂ := n * (n * (n + m) + m) * E * (l + h)
  let J := (2 * 12 - U * W) * U * (1 + C) * ((n + m) ^ 2 - m) * (z * (l + h) + m * h)
  (z * (2 * 12 + W) + U * W * m - 2 * 12 * C) * D₁ * D₂ +
    C * (2 * 12 * (l * p.1 - h * b) * E * D₂ - D₁ * J)
end


inductive Part
| low | high
deriving DecidableEq

/-- The separating curve is tangent to 2w = 1-U. The correction of degree
three fits the next term at U = 1 while keeping both endpoints fixed. -/
def formula {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ] [OfNat R 1] [OfNat R 2]
    [OfNat R 4] [OfNat R 8] [OfNat R 12] [OfNat R 13] (a : Bool) (p : Part) (C u r m : R) : R :=
  let x := 1 - u
  let d := 12 * x + 13 * x ^ 2 - x ^ 3
  match p with
  | .low => ray a C u (d * r) m
  | .high => ray a C u (d + (2 * 12 - d) * r) m

def rayRow (a : Bool) (p : Part) : Expr := formula a p (.var 0) (.var 1) (.var 2) (.var 3)

open Small33 (unit)

def halves (high : Bool) : Region :=
  ⟨unit, if high then ⟨1, 2, 2⟩ else ⟨0, 1, 2⟩, unit, unit⟩

end
end SPR.N8.AngularTables33
