import SPR.N8.Gram.Replace
import SPR.N8.Panels.Formulas
import SPR.N8.Certificate.Orthant

/-!
# The six charts for the bound at the lower odd root
-/

namespace SPR.N8.RateTables12

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


/-- The last two arguments are σ and T, both in the unit interval. -/
def expression {R : Type} [Add R] [Mul R] [Sub R]
    [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4]
    (upper : Bool) (Z e b t s T : R) : R :=
  let I := b + e
  let N := I + b * Z
  let X := 1 + t
  let V := 1 + t * I
  let B := b * (1 + Z) * (X * N - V * s)
  let A₀ := 4 * b * b * (1 + Z)
  let A := b * b * (1 + Z) * (1 + e) + 3 * I * (b * (1 + Z) + e)
  let p := if upper then 3 else 2 + e * Z
  2 * A * I * (X * N - V) * B + 2 * A₀ * V * b * X * (N - I * s) * (B - (I - 1) * N * T)-
    p * A₀ * I * (X * N - V * T * s) * (B + V * b * Z * T)

def original (upper : Bool) : Expr :=
  expression upper (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

inductive Chart
  | A | B | C | D | E | F
  deriving DecidableEq

/-- Parametrization of a bounded coordinate by a nonnegative one. -/
def unit (i : ℕ) : Change := ⟨i, .var i, 1 + (.var i : Expr)⟩

namespace Chart

def upper : Chart → Bool
  | D | F => true
  | _ => false

def num (p : Chart) : Expr :=
  let y : Expr := .var 1
  if p.upper then 1 + y * ((.var 0 : Expr) - 1) else y

def first (p : Chart) : Change :=
  match p with
  | A | B => ⟨1, .var 1, 1⟩
  | _ => ⟨1, p.num, .var 0⟩

def second (p : Chart) : Change :=
  let z : Expr := .var 0
  let w : Expr := .var 2
  match p with
  | A => ⟨2, 2 + w, z * (1 + z)⟩
  | B | C | D => ⟨2, 31 - 11 * z + w, 16⟩
  | E | F => ⟨2, z * (1 + z) + p.num + w, z * (1 + z)⟩

def band (p : Chart) : Change :=
  let u : Expr := .var 0
  match p with
  | A => ⟨0, 4 * u, 5 + 5 * u⟩
  | B => ⟨0, 4 + 5 * u, 5 + 5 * u⟩
  | C | D => ⟨0, 5 + 6 * u, 5 + 5 * u⟩
  | E | F => ⟨0, 6 + u, 5⟩

def input (p : Chart) : Expr :=
  p.second.clear (p.first.clear (original p.upper))

def table (p : Chart) : Expr :=
  (unit 5).clear ((unit 4).clear (p.band.clear ((unit 1).clear p.input)))

end Chart

end
end SPR.N8.RateTables12
