import SPR.N9.Radial.Chart

/-!
# Clear the first fixed gain at either endpoint
-/
namespace SPR.N9.Radial
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

namespace First

/-- Numerator of the affine test at F = F₁/F₀. Setting F₀ = 0 reads its slope. -/
def form {A : Type} [Add A] [Sub A] [Mul A] [Pow A ℕ] [NatCast A]
    (lower : Bool) (h D i t R j F₁ F₀ : A) :=
  let d := h + D
  let g := d + i
  let b := t + R + j
  let u := h + t
  let U := h + b
  let L := h + t + R
  let p := g + t
  let q := g + b
  let Δ := R + j
  let e := D + D + i
  let V := (d + b) * e - D^2
  let v := (d + t) * e - D^2
  let T := U * (t * U + h * j)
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
  let expense := F₀ * (q^2 - t * q) * N 2 * U + h * (F₁ - F₀ * t * b)
  (S * N 2 * U - A₀ * expense) * (h * L * e) + A₀ * F₀ * N 2 * U * D^2 * T

def atFloor {A : Type} [Add A] [Sub A] [Mul A] [Pow A ℕ] [NatCast A]
    (lower small : Bool) (h D i t R j : A) :=
  form lower h D i t R j (if small then (h + D + i)^3 else (t + R + j)^2)
    (if small then h + D else N 1)

def check (lower small : Bool) := expr (atFloor lower small) small

end First

end
end SPR.N9.Radial
