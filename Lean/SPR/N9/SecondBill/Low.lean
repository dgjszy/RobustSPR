import SPR.N9.Radial.Chart

/-!
# Two endpoints with a common cap on the remote root
-/
namespace SPR.N9.SecondBill
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

namespace Low

/-- Numerator of the second fee less its fixed demand.
The factor H of the lower endpoint has already been canceled. -/
def form {A : Type} [Add A] [Sub A] [Mul A] [Pow A ℕ] [NatCast A]
    (lower : Bool) (h D i t R j F₁ F₀ : A) :=
  let d := h + D
  let g := d + i
  let b := t + R + j
  let u := h + t
  let U := h + b
  let p := g + t
  let q := g + b
  let v := d + t
  let V := d + b
  let L := u + R
  let M := v + R
  let Δ := R + j
  let e := D + D + i
  let V₀ := V * e - D^2
  let v₀ := v * e - D^2
  let W := g * j + N 2 * t * Δ
  let H := W + R * Δ
  let W' := if lower then W else N 1
  let a := if lower then t * H else b
  let w := if lower then t * R else N 1
  let J := v * (p * v₀ + U * (v₀ + q * e)) + U * q * V₀
  let K := V * (q * V₀ + U * (V₀ + q * e)) + U * q * V₀
  let side := if lower then q * V₀ * V else N 1
  let B := p * v₀ * v * side
  let X := if lower then u * (W' - w) * K * p * v₀ * v + U * w * J * side else U * J
  let n := u * U * W' * B + U * Δ * w * J * side
  let S := n * a * F₀ + (F₁ * W' - F₀ * a * b) * X
  let Y := p * v₀ * (if lower then V₀ * t else b)
  let Q := if lower then Y * W * H else Y
  let r := if lower then N 1 else q * V
  let R₁ := (d + L) * V + h * L
  let C := V * d * R₁ * (M + i) + i * L * M * (V^2 + h * V + d * h)
  let T := U * (t * U + h * j)
  let Z := U * (t * V * L + j * u * d)
  let m := h * V * L * v - Z
  let z := (S * r * d^2 * M^2 * V * h * L -
    Q * C * q^2 * F₀ * (V^2 * h * v * L + i * m)) * e + Q * F₀ * C * D^2 * T * q^2 * v
  let z := z * R₁ + Q * F₀ * C * e * h * V * q * (q * T * v * L + V * L * Z)
  let dr := t * U + h * j
  let rem := N 3 * d * t * (N 2 * q^2 * v * H * F₀ * dr -
    N 3 * d * h * L * (F₁ * W - F₀ * t * b * H))
  z * N 2 * q * v * dr * (if lower then N 1 else H) +
    Y * W' * C * U * rem * h * V * L * e * R₁

def atFloor {A : Type} [Add A] [Sub A] [Mul A] [Pow A ℕ] [NatCast A]
    (lower small : Bool) (h D i t R j : A) :=
  let z := form lower h D i t R j (if small then (h + D + i)^3 else (t + R + j)^2)
    (if small then h + D else N 1)
  if lower && small then (h * (h + D) + t * (t + R + j)) * z else z

def check (lower small : Bool) := Radial.expr (atFloor lower small) small

def slope (lower : Bool) :=
  let z := form (A := Expr) lower (N 1) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (N 1) (N 0)
  if lower then (N 1 * (N 1 + .var 0) + .var 2 * (.var 2 + .var 3 + .var 4)) * z else z

end Low

end
end SPR.N9.SecondBill
