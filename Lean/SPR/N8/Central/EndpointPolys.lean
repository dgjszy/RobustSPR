import SPR.N8.Certificate.Positive

/-!
# Coefficient tests for the two extreme root configurations

Use the independent positive lengths e, U, H, z, m and δ. In the
first expression a direct expansion has negative terms. Multiply by
four times its constant part and subtract a square before packing.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate

namespace Endpoints

section

variable {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ]

/-- Polynomial after clearing the denominators at the first endpoint. -/
def Q (e U H z m δ : R) :=
  let a := e+H+m
  let b := a+δ
  let s := b+H
  let u := s+z
  let d := u+U
  let K := H+z+U
  let N := K+(H+z+δ)
  let M := (H+z+δ)*(K+δ)
  let A := (U+z)*(H+m+δ+K)^2*a*b*N
  let B := d*U*u*a*b*(K*N+M)
  let C := U*s*e^2*(K*a*N+d*M)
  u ^ 2 * A + d * C - u * B

/-- Cleared expression with the improved bound for a small second root. -/
def R₁ (e U H z m δ : R) :=
  let a := e+H+m
  let b := a+δ
  let s := b+H
  let u := s+z
  let d := u+U
  let K := H+z+U
  let N := K+(H+z+δ)
  let M := (H+z+δ)*(K+δ)
  let A := (U+z)*(H+m+δ+K)^2*a*b*N
  let B := d*U*u*a*b*(K*N+M)
  let C := U*s*e^2*(K*a*N+d*M)
  u * (u + d) * A + d * C - d * B

variable [OfNat R 0] [OfNat R 2] [OfNat R 4] [OfNat R 6]

/-- Absolute value of the adverse linear terms in e. -/
def correction (U H z δ : R) :=
  H * U ^ 2 * (H + δ) * (4 * H ^ 3 + 6 * H ^ 2 * δ + 4 * H * δ ^ 2 + δ ^ 3 + U * (2 * H + δ +
      z) ^ 2)

def square (e U H z m δ : R) :=
  let B := Q 0 U H z 0 δ
  4 * B * Q e U H z m δ - (2 * B - e * correction U H z δ) ^ 2

end

scoped instance : Add Expr := ⟨Expr.add⟩
scoped instance : Sub Expr := ⟨Expr.sub⟩
scoped instance : Mul Expr := ⟨Expr.mul⟩
scoped instance : Pow Expr ℕ := ⟨Expr.pow⟩
scoped instance (n : ℕ) : OfNat Expr n := ⟨Expr.natCast n⟩

def r := R₁ (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
def q := square (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
def base : Expr := Q 0 (.var 1) (.var 2) (.var 3) 0 (.var 5) - Expr.var 1 * Expr.var 2 ^ 7

theorem base_checked : Radix.check 6 base = true := by decide +kernel
theorem r_checked : Radix.check 6 r = true := by decide +kernel
theorem q_checked : Radix.check 6 q = true := by decide +kernel

end Endpoints

end
end SPR.N8.Central
