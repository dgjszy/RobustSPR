import SPR.N8.Panels.Formulas

/-!
# Three cleared polynomials for the auxiliary intersection
-/

noncomputable section
namespace SPR.N9.FreeTable

open SPR.N8 Gram Lean.Grind.CommRing
open scoped SPR.N8.Panels

inductive Zone
  | small | large | short | middle
  deriving DecidableEq

def Zone.full : Zone → Bool
  | .small | .large => true
  | _ => false

/-- Numerator and denominator of the two comparisons in the first root. -/
structure Rates (R : Type) where
  T : R
  v : R
  r : R
  k : R
  j : R

section

variable {R : Type} [Add R] [Mul R] [Sub R] [OfNat R 1] [OfNat R 2]

/-- Deficit W, and both factors P and Q of the geometric mean.
Row.Good subtracts J and K from I. -/
def formula (zone : Zone) (c : Rates R) (C b m o a : R) : Row R :=
  let z := C * b
  let n := z + 1
  let E := z + m
  let M := n * (n + c.T) + m * (1 + n + c.T)
  let RN := m * (1 + c.T)
  let QN := n * m * E
  let f := (n * M + RN) * (1 + c.T)
  let B := ((m + 1) * M - RN) * (1 + c.T) + QN
  let h := (n * M + RN) * (n + c.T)
  let G := ((m + n) * M - RN) * (n + c.T) + QN
  let r := z * (c.v + c.r * C) * o
  let O := (C + 1) * c.v + r
  let J := n * c.k + c.j
  let X₁ := f * (O - c.v)
  let X := if zone.full then X₁+b * r * B else
    if zone = .middle then 2 * X₁+b * r * B else X₁
  let B' := if zone = .middle then 2 * B else B
  let Y := C * h * c.v
  let μ := z * z * G * O + (1 - b) * Y * n * E
  let M₀ := G * n * E
  let L := 1 - b * a
  let R₀ := if zone.full then 1 else 1 - a
  let A := if zone = .small then X * (1 - a) else X - b * a * B'*O
  let H := X * M₀+μ * B'*L
  let D := if zone = .small then H * O - μ * A else X * M₀*O + μ * (B'*O - X)
  let T := J * H - z * c.k * A * M₀
  let K := (1 - b) * H + b * A * M₀
  let Z := b * J + z * c.k * (1 - b)
  let Q := if zone.full then X * a else A * a
  let I := C * c.k + a * (J - z * c.k)
  let W := n * (C + m * a) * D * (T * R₀-Z * Q * M₀)-
    R₀*(C * O * L * H * T + n * n * E * E * Y * A * ((L * J + (1 - b) * I) * H + b * a * J * A * M₀))
  let P := n * (C + m * a) * D * I * K * R₀
  let V := n * n * J * E * E * Y * K * Q
  ⟨W + P + V,P,V⟩
end

def raw (zone : Zone) (c : Rates Expr) : Row Expr :=
  formula zone c (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)


end SPR.N9.FreeTable
end
