import SPR.N8.BandTables12.Point

/-!
# Cleared polynomials for the adjusted comparison line
-/

namespace SPR.N8.TurnTables11

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


open BandTables12

/-- After cancellation of m, the short interval would require this
polynomial to be negative. The Boolean chooses the branch of the price. -/
def short {R : Type} [Add R] [Mul R] [Sub R]
    [OfNat R 1] [OfNat R 2] [OfNat R 4] [OfNat R 6]
    [OfNat R 9] [OfNat R 14] [OfNat R 126]
    (a : Bool) (C U w m : R) : R :=
  let z := C * U
  let n := 1 + z
  let A := if a then n else n * (n + m) + m
  let B := U * (1 + C) * (if a then 1 else n + n * m + m * m)
  let r := 9 + 6 * w - 2 * (w * w)
  let f := w * (2 - w)
  let L := 14 - 4 * f
  let Z := C * (14 * U + f * (1 - U))
  let D₁ := Z * r * B + 126 * m * A
  let D₂ := n * (n * (n + m) + m) * (z + m) * r * L
  let J := (1 - U * w) * U * (1 + C) * ((n + m) * (n + m) - m) * (Z * r + 14 * m * (r - 9))
  (z * (1 + w) + U * w * m - C) * D₁ * D₂ + C * (14 * (9 * A - (r - 9) * B) * (z + m) * D₂ - D₁ * J)

/-- The difference between the long interval lower bound and 7/10
after clearing the positive factors. -/
def long {R : Type} [Add R] [Mul R] [Sub R]
    [OfNat R 1] [OfNat R 7] [OfNat R 8] [OfNat R 13]
    [OfNat R 16] [OfNat R 160]
    (a : Bool) (C U w m : R) : R :=
  let z := C * U
  let n := 1 + z
  let v := 1 - m
  let A := if a then n else n * (n + m) + m
  let B := if a then 1 else n + n * m + m * m
  let Z := 16 * z + 8 * m + n * w * (1 - U)
  let X := (1 - U * w) * (1 + C) * C * C * ((n + m) * (n + m) - m) * Z
  let Y := 13 * n * (n * (n + m) + m) * (C + m) * (C + w * m) * (z + m)
  let V := 16 * (C + m) * (C + w * m) + v * w * Z
  160 * (C + w * m) * ((1 + C) * B * (z + m) * Y + v * A * (C * Y - m * X)) -
    7 * V * B * (n * Y + v * U * X)

def first (a : Bool) : Expr := short a (.var 0) (.var 1) (.var 2) (.var 3)
def second (a : Bool) : Expr := long a (.var 0) (.var 1) (.var 2) (.var 3)

def stretch (i a b : ℕ) : Change :=
  ⟨i, (.num a : Expr) * .var i, .num b + (.num b : Expr) * .var i⟩

def ray : Change := ⟨0, 4 + 5 * (.var 0 : Expr), 5⟩

/-- Split U at 1/2. Only the right half requires a further split in w. -/
def firstTable (a u t : Bool) : Expr :=
  let e := (band 1 u.toNat 2).clear ((stretch 0 4 5).clear (first a))
  let p := if u then (band 2 t.toNat 2).clear e else (band 2 0 1).clear e
  (stretch 3 7 10).clear p

def secondTable (a : Bool) : Expr :=
  (stretch 3 7 10).clear ((band 2 0 1).clear ((band 1 0 1).clear (ray.clear (second a))))

end
end SPR.N8.TurnTables11
