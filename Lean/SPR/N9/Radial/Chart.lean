import SPR.N9.HighBill.Gate

/-!
# Normalize the two area floors at their common radius
-/
namespace SPR.N9.Radial
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

abbrev Form (A : Type) := A → A → A → A → A → A → A

/-- y is the excess of the larger radius over the smaller, in units of the smaller.
The last interval has length one before the radial rescaling. -/
def chart {A : Type} [Add A] [Mul A] [Pow A ℕ] [NatCast A]
    (f : Form A) (small : Bool) (D x t R y : A) :=
  let z := N 1 + y
  let h := (t + R + N 1) * (if small then z else N 1)
  let d := N 1 + D
  let m := d * (N 1 + x)^3 * (if small then N 1 else z)
  f h (h * D) (h * d * (x * (x + N 2))) (m * t) (m * R) m

def expr (f : Form Expr) (small : Bool) :=
  chart f small (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

def args (D x t R y : ℝ) : ℕ → ℝ
  | 0 => D
  | 1 => x
  | 2 => t
  | 3 => R
  | _ => y

theorem inputs {D x t R y : ℝ} (hd : 0 ≤ D) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hr : 0 ≤ R) (hy : 0 ≤ y) (n : ℕ) : 0 ≤ args D x t R y n := by
  unfold args
  split <;> assumption

end
end SPR.N9.Radial
