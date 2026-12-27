import SPR.N9.LowJet.Interpolate

/-!
# One cleared price and angle expression for all eight pairs
-/
namespace SPR.N9.Fold
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

/-- D times the divided cubic denominator. Only 1-v has been cancelled. -/
def reach (v a U V P J L M Y : R) :=
  U * V * L ^ 3 + v * a * ((V + P) * L ^ 3 - P * J * Y * (M ^ 2 + M * L + L ^ 2))

def fee (G Y a y d D F C Z r W N₀ : R) :=
  G * (Z + r * d * D * F) * ((y + r * D) * W + a * N₀) -
    Y * (y + r * D) * (C + r * D * F) * d * W

def angle (Y s b d D F C Z x l : R) :=
  ((N 2 * s - N 1 - Y * b) * l - Y * (N 1 - b) * x) * (l * C + x * D * F) *
      (Z + b * d * D * F) -
    (N 1 - b) * (l ^ 2 - N 2 * s * x * l + Y * x ^ 2) * (d * C - Z) * D * F

/-- Both charts use the common multiplier Y³ on the angular term. -/
def total (right last : Bool) (v a b Y s h k m n : R) :=
  let y := v * a
  let d := N 1 + a
  let D := N 1 - a
  let G := N 1 - (N 1 - v) * a ^ 2
  let P := y + b * D
  let U := a + b * D
  let V := a + h * D
  let J := y + h * D
  let A := d * P + k * D * (Y - D)
  let B := d * U + k * D * (Y - D)
  let F := y * A + G * P * B
  let C := y * F + G * (a - y) * P * A
  let Z := y * (d * F - A ^ 2)
  let M := D + a * Y
  let L := D + y * Y
  let W := reach v a U V P J L M Y
  let x := if last then a + b * Y else h
  let l := if last then d else N 1
  let r := if right then b else N 0
  let c := if right then N 1 else a * y
  m * fee G Y a y d D F C Z r W (U * V * L ^ 3) +
    n * c * Y ^ 3 * angle Y s b d D F C Z x l
end

/-- The last two slots will be replaced by nonnegative interpolants. -/
def source (upper right last : Bool) :=
  let b := Expr.var 2
  let H := Expr.var 5
  total right last (.var 0) (.var 1) b (.var 3) (.var 4)
    (if upper then b else H) (if upper then H else b) (.var 6) (.var 7)
end
end SPR.N9.Fold
