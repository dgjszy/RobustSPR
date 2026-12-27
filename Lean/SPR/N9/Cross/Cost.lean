import SPR.N9.Cross.Branch

/-!
# Two endpoint tests with the same secant and chart parameters
-/

namespace SPR.N9.Cross

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue

namespace Cost

scoped instance : Add Expr := ⟨Expr.add⟩
scoped instance : Sub Expr := ⟨Expr.sub⟩
scoped instance : Mul Expr := ⟨Expr.mul⟩
scoped instance : Pow Expr ℕ := ⟨Expr.pow⟩
scoped instance : NatCast Expr := ⟨Expr.natCast⟩

section

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def N (n : ℕ) : R := (n : R)



def core (y q d n s t a b B g p m h U V D : R) :=
  let J := N 236 * b ^ 2 + (N 1120 * (a + g) - N 2800 * y * d) * b -
    (N 425 * a ^ 2 + N 600 * a * g + N 400 * s ^ 2 * y ^ 2 + N 100 * n * y * (B - y * d))
  let L := ((N 1120 * n - N 1680 * d) * y + N 420 * B) * U * V -
    N 1120 * (p + h) * y * V - N 2240 * m * y * U
  let F := (J - N 4480 * (s - t) * d * y ^ 2) * U ^ 2 * V - N 800 * p ^ 2 * y ^ 2 * V + B * L * U
  let R₀ := N 6720 * d ^ 2 * y ^ 2 * U ^ 2 * V
  let G := N 1120 * (N 1 + q) * b * (n + t) * y * (d + t) * U ^ 3 * V
  (F * (N 1 + q) - R₀ * (N 1 - q)) * D + G

/-- right selects the far endpoint for a-r. The denominator for H is
evaluated at the far endpoint in both tests. -/
def form (right : Bool) (x y u v w q : R) :=
  let d := N 3 + x + y
  let s := N 1 + x
  let t := N 1 + y
  let n := s * t
  let L := (N 2 + x) * (N 2 + y)
  let U := N 1 + u
  let V := U + v
  let a := t * (d + s + L * u)
  let b := a + t * L * v
  let B := y * (d + t) + w * b
  let g := if right then a - y * d else L * U
  let p := s + n * u
  let m := s + n * (u + v)
  let h := if right then y * s * u else N 0
  let D := (N 2 + x) * y * u + ((d + t) * U + x * y * u) * q
  core y q d n s t a b B g p m h U V D * (N 1 + w)

end

def expression (right : Bool) :=
  form right (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def inputs (x y u v w q : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => y
  | 2 => u
  | 3 => v
  | 4 => w
  | _ => q

theorem certified {right : Bool} (h : Split.Good (expression right))
    {x y u v w q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hq : 0 ≤ q) : 0 ≤ form right x y u v w q := by
  cases right <;> apply h (inputs x y u v w q) <;> intro i <;>
    match i with
    | 0 => exact hx
    | 1 => exact hy
    | 2 => exact hu
    | 3 => exact hv
    | 4 => exact hw
    | i + 5 => exact hq

end Cost
end
end SPR.N9.Cross

