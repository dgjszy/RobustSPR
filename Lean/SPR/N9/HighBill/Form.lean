import SPR.N9.PairBridge.Local
import SPR.N9.PairCone.Form

/-!
# Homogeneous coefficient of the large fourth-root parameter
-/
namespace SPR.N9.HighBill
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

/-- two selects the longer chain of poles. lower selects the lower endpoint
of the permitted interval for a. No displaced pole is needed for this test. -/
def raw {A : Type} [Add A] [Sub A] [Mul A] [Pow A ℕ] (two lower : Bool)
    (h D i t R j : A) :=
  let d := h + D
  let g := d + i
  let b := t + R + j
  let u := h + t
  let U := h + b
  let L := h + t + R
  let p := g + t
  let q := g + b
  let v := d + t
  let V := d + b
  let M := v + R
  let Δ := R + j
  let m := h * V * L * v - U * (t * V * L + j * u * d)
  let C := V * d * ((d + L) * V + h * L) * (M + i) + i * L * M * (V^2 + h * V + d * h)
  let K := V * q + U * (V + (if two then q + q else q))
  let vv := if two then v^2 else v
  let J := p * vv + U * (if two then V^2 + p * (v + V) else V + p)
  let w := t * R
  let s := g * j + t * Δ + t * Δ - w
  let den := if lower then t * (s + w + R * Δ) else b
  let X := if lower then u * s * K * p * vv + U * w * J * q * V else U * J * q * V
  let left := X * V * L * g^2 * h
  if two then left * d * M^2 - q^2 * C * m * p * v * den
  else left - d * q^3 * m * p * den

def source (two lower : Bool) :=
  let y := raw two lower (N 1 : Expr) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
  if two && lower then
    (N 1 + Expr.var 0 + Expr.var 2 * (Expr.var 2 + Expr.var 3 + Expr.var 4)) * y
  else y

end
end SPR.N9.HighBill
