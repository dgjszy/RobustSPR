import SPR.N8.Slope.Cube

/-!
# One charge for all deficits of the five-term slope eliminant
-/

namespace SPR.N9.Slant

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue

namespace Test

scoped instance : Add Expr := ⟨Expr.add⟩
scoped instance : Sub Expr := ⟨Expr.sub⟩
scoped instance : Mul Expr := ⟨Expr.mul⟩
scoped instance : Pow Expr ℕ := ⟨Expr.pow⟩
scoped instance : NatCast Expr := ⟨Expr.natCast⟩

section

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def N (n : ℕ) : R := (n : R)

/-- The variable w is scaled by a. The denominator and numerator use a². -/
def form (h u t V z : R) :=
  let a := N 2 + V
  let x := t * V
  let n := x * (N 1 + z)
  let w := u * x
  let A := n + x
  let B := n * x
  let E := (N 1 + h * n) * (N 1 + h * x)
  let D := N 1 - (N 1 - h) * (A + h * B)
  let g := N 3 - N 3 * h * t + (h * t) ^ 2
  let r := h * t
  let p := u * V
  let d := N 6 - N 8 * r + N 3 * r ^ 2
  let H₂ := g * a ^ 2 + (N 3 * g - N 1) * p * a + d * p ^ 2
  let L₂ := t ^ 3 * ((N 3 - r) * a + N 3 * p * (N 2 - r)) * a - t ^ 2 * (N 2 * p + r * a) * D * a+
    d * (a + p) * (a * B - w * (A - (N 1 - h) * B))
  let H₃ := N 1 + (N 1 - r) * g
  let L₃ := t ^ 2 * (g + N 3 - r) + t * D * ((N 1 - r) * (N 3 - r) - N 1)
  let f := (N 1 - t) * (N 4 * (N 1 - u) ^ 2 + N 3 * u * (N 1 - u) + a * u ^ 2) + t * (N 1 - u) ^ 2
  let H := N 3 * t * H₂ + f * a ^ 2 * H₃
  let L := N 3 * L₂ + f * a ^ 2 * L₃
  let M := (N 2 * A + D) * H + h * L
  let J := N 36 * ((N 2 * B - A - h * B) * H - L + M) * a ^ 2 -
    N 36 * (N 1 - h) * x * (a * M - x * H)+
    E * H * (N 9 * (t * a - w) ^ 2 + N 12 * (N 2 * t * a + w) * t * a - (N 2 * t * a + N 4 * w) ^ 2)
  let J₁ := N 12 * (N 2 * t * a + w) * E + N 36 * (a * (N 1 + A + h * B) - (N 1 - h) * x)
  let P := N 2 * (n * a - w) * (x * a - w) * (w + t * a) * w * H -
    N 4 * w * (x - w) * (a * M - (x + w) * H) * (a + w)
  let P₁ := (n * a - w) * (x * a - w) * (w + t * a) + N 4 * w * (x - w) * (a + w)
  let C := N 1728 * x ^ 3 * a ^ 6 * z * u * (N 1 - u) * (N 1 - h) ^ 4 * (N 1 - t) ^ 5*
    (N 1 - (N 1 - h) * (N 1 - t) * x * z)
  (J * P₁ + P * J₁ - C) * (u + (N 1 - u)) ^ 2

end

def expression := form (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4)

set_option maxHeartbeats 8000000 in
-- Check all coefficients simultaneously in the kernel.
theorem checked : SPR.N8.Slope.Mixed.test expression = true := by decide +kernel

end Test

end
end SPR.N9.Slant

