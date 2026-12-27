import SPR.N9.Radial.Chart

/-!
# Affine upper gain at the first fee
-/
namespace SPR.N9.Radial
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

namespace Moving

/-- Numerator of the affine test at F = F₁/F₀. Setting F₀ = 0 reads its slope. -/
def form {A : Type} [Add A] [Sub A] [Mul A] [Pow A ℕ] [NatCast A]
    (lower : Bool) (h D i t R j F₁ F₀ : A) :=
  let d := h + D
  let g := d + i
  let b := t + R + j
  let u := h + t
  let U := h + b
  let p := g + t
  let q := g + b
  let Δ := R + j
  let e := D + D + i
  let V := (d + b) * e - D^2
  let v := (d + t) * e - D^2
  let W := if lower then g * j + N 2 * t * Δ else N 1
  let a := if lower then t * (W + R * Δ) else b
  let w := if lower then t * R else N 1
  let J := p * v + U * (v + q * e)
  let K := q * V + U * (V + q * e)
  let side := if lower then q * V else N 1
  let B := p * v * side
  let X := if lower then u * (W - w) * K * p * v + U * w * J * side else U * J
  let n := u * U * W * B + U * Δ * w * J * side
  let S := n * a * F₀ + (F₁ * W - F₀ * a * b) * X
  let A₀ := W * B * a
  let L := h + t + R
  let T := U * (t * U + h * j)
  let V' := d + b
  let v' := d + t
  let m := h * V' * L * v' - U * (t * V' * L + j * u * d)
  (S - A₀ * F₀ * q^2) * N 2 * V' * g^2 * h * v' * e * L * V' +
    A₀ * F₀ * (N 2 * V' * g^2 * v' * D^2 + q^2 * d * t * v' * e) * T * V' -
    A₀ * q^2 * d * (F₁ - F₀ * g^2) * m * N 2 * e

def atFloor {A : Type} [Add A] [Sub A] [Mul A] [Pow A ℕ] [NatCast A]
    (lower small : Bool) (h D i t R j : A) :=
  form lower h D i t R j (if small then (h + D + i)^3 else (t + R + j)^2)
    (if small then h + D else N 1)

def check (lower small : Bool) := expr (atFloor lower small) small

end Moving

end
end SPR.N9.Radial
