import SPR.N9.Cross.Branch

/-!
# One square accounts for the full quartic width cone
-/

namespace SPR.N9.Cross

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue

namespace Cone

scoped instance : Add Expr := ⟨Expr.add⟩
scoped instance : Sub Expr := ⟨Expr.sub⟩
scoped instance : Mul Expr := ⟨Expr.mul⟩
scoped instance : Pow Expr ℕ := ⟨Expr.pow⟩
scoped instance : NatCast Expr := ⟨Expr.natCast⟩

section

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def N (n : ℕ) : R := (n : R)


/-- Homogenized total, derivative, and their common two-point comparison. -/
def total (r s a b c d e : R) :=
  a * s ^ 4 + b * r * s ^ 3 + c * r ^ 2 * s ^ 2 + d * r ^ 3 * s + e * r ^ 4

def slope (r s b c d e : R) :=
  b * s ^ 4 + N 2 * c * r * s ^ 3 + N 3 * d * r ^ 2 * s ^ 2 + N 4 * e * r ^ 3 * s

def residual (x r s a b c d e : R) :=
  let h := total r s a b c d e
  let j := slope r s b c d e
  (N 4 * a + N 3 * b + N 2 * c + d) * h * (N 1 + x) ^ 2 -
    x ^ 2 * (N 4 * h - j) * (a + b + c + d + e)

def repair (x a e : R) :=
  x ^ 2 * (N 150 + N 800 * x + N 800 * x ^ 2 + N 80 * x ^ 3) * (N 10 * a - e) ^ 2

def form (x a b c d e : R) :=
  residual x (N 2 + N 7 * x) (N 7 * (N 1 + x)) a b c d e - repair x a e

end

def expression := form (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

theorem checked : Radix.check 6 expression = true := by decide +kernel

def args (x a b c d e : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | _ => e

theorem certified {x a b c d e : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ residual x (2 + 7 * x) (7 * (1 + x)) a b c d e := by
  have h : 0 ≤ form x a b c d e := by
    apply Radix.sound checked (args x a b c d e)
    intro i
    match i with
    | 0 => exact hx
    | 1 => exact ha
    | 2 => exact hb
    | 3 => exact hc
    | 4 => exact hd
    | i + 5 => exact he
  have h₀ : 0 ≤ repair x a e := by
    simp only [repair,N,Nat.cast_ofNat]
    positivity
  simp only [form,N,Nat.cast_ofNat,Nat.cast_one,sub_nonneg] at h
  exact h₀.trans h

end Cone
end
end SPR.N9.Cross

