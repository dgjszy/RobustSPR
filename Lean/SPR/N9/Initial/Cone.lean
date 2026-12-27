import SPR.N8.Certificate.Positive

/-!
# Six nonnegative excesses for the central chord
-/

namespace SPR.N9.Initial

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


def scaled (X f Y T A B E z : R) :=
  let lhs := (T * (Y + f) - A * f) ^ 2 *
    (N 5 * T + B * f) ^ 2 * (N 5 * T + X * f) * (T - f) * ((N 5 + X) * (T + f) - E * f)
  let rhs := z * f * (N 5 * (T + Y) * (Y + f) * (X + N 5) +
    (N 2 * B + X) * f * (Y + f) * (X + N 5)-
    N 10 * A * f * (X + N 5) - N 5 * E * f * (Y + f)) * (Y + f) * T ^ 5 * N 25
  lhs - rhs - N 1

/-- Simultaneous lower bounds on the scales x, C, v/(v-u), n
and upper bounds on the two growth parameters A, s. -/
def form (x c z b n s : R) :=
  let X := x + N 8
  let f := N 2 * X - N 5
  let Y := N 3 * X + c * f
  let T := Y + z * f
  let A := N 2 * Y - b * (Y + f)
  let B := X + N 5 * n
  let E := N 2 * X - s * (N 5 + X)
  scaled X f Y T A B E z

end

def expression := form (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

set_option maxHeartbeats 4000000 in
-- One packed comparison for the entire six - dimensional orthant.
theorem checked : Radix.check 6 expression = true := by decide +kernel

def inputs (x c z b n s : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => c
  | 2 => z
  | 3 => b
  | 4 => n
  | _ => s

theorem certified {x c z b n s : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (hn : 0 ≤ n) (hs : 0 ≤ s) : 0 ≤ form x c z b n s := by
  apply Radix.sound checked (inputs x c z b n s)
  intro i
  match i with
  | 0 => exact hx
  | 1 => exact hc
  | 2 => exact hz
  | 3 => exact hb
  | 4 => exact hn
  | i + 5 => exact hs

end Cone

end
end SPR.N9.Initial


