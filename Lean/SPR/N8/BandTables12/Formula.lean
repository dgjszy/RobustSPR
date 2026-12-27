import SPR.N8.BandTables12.Closed

/-!
# Cleared forms for the two price bands and the large - distance band
-/

namespace SPR.N8.BandTables12

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


/-- Near band, V at most two and q at most e. The large-price comparison
uses the endpoint x=1 regardless of the half containing u. -/
def near {R : Type} [Add R] [Mul R] [Sub R] [OfNat R 1] [OfNat R 2]
    (high right : Bool) (b y z x u : R) : R :=
  let V := 1 + z
  let N := 1 + b + y
  let I := N + b * V
  let T := 1 + b * V
  let X := I - u * b
  let P := 2 + (if high then 1 else x)
  let B := u * (1 - u)
  let H := 2 * B * ((1 + V) * T * N - V * b * (N - b))
  let D := N * (P * V * X - 2 * B * (1 + V) * (N - 1))
  let S := T * D + (N - 1) * H
  let C := H * (S - u * b * D)
  let A := S * ((T - u * b) * D - H * X)
  let Z := (N + T - b) * (T + b) * P * N
  if high then N * (T + b) * A - I * (N + T) * C * (T - b)
  else if right then S * (D * Z - 2 * (1 - u) * (S - b * D) * (N + T) * I) - (1 + x * N) * C * Z
  else A - (1 + x * N) * C * (T - b)

/-- The second comparison has two choices of G and two weights. -/
def far {R : Type} [Add R] [Mul R] [Sub R]
    [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4]
    (long right : Bool) (y E z w : R) : R :=
  let N := if long then 1 + y + E else 1 + y + 2 * E
  let Q := if long then y else 1 + E
  let V := if long then 2 + z else 1 + z
  let v := if long then 1 else z
  let L := V * Q
  let I := N + L
  let T := L + E
  let U := 3 * N
  let b := if right then U - (N + Q) * w else (2 * N - Q) * w
  let X := U * I - b * Q
  let H := if right then (U - b) * ((N - Q) * (T - Q) + Q * N) else b * (I * T - L * N)
  let D := if right then N * X - (U - b) * (N - Q) * (N - E) else N * V * X - b * I * (N - E)
  let S := T * D + (N - E) * H
  let C := b * Q * D + H * X
  let B := I * S * (N + T - Q) + V * (N - Q) * (S - Q * D) * (N + T)
  let J := I * (4 * N + 2 * L) * b * (U - b) * (U * S - b * Q * D) * B
  let F := N * X * V * (N + T - Q) * (T + Q) * (4 * N + L)
  let A := (T * U * D - C) * F
  let A₁ := U * D * F - (U - b) * I * (S - Q * D) * (N + T) * X * V * (4 * N + L)
  U * S * (v * A + (1 - v) * A₁ * (T - Q)) - J * (T - Q)

def first (high right : Bool) : Expr :=
  near high right (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

def second (long right : Bool) : Expr :=
  far long right (.var 0) (.var 1) (.var 2) (.var 3)

def firstTable (hi r : Bool) : Expr :=
  (band 4 r.toNat 2).clear ((band 3 0 1).clear
    ((band 2 0 1).clear ((band 0 0 1).clear (first hi r))))

def secondTable (l r h : Bool) : Expr :=
  let e := (band 3 0 1).clear (second l r)
  if l then e else (band 2 h.toNat 2).clear e

end
end SPR.N8.BandTables12
