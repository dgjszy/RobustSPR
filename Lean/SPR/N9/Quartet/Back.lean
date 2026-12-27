import SPR.N9.Quartet.Charts

/-!
# Undo the fractional substitutions with explicit positive denominators
-/

namespace SPR.N9.Quartet

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

namespace Seal


open Cross.Split

def point (u v w : ℝ) : ℕ → ℝ
  | 0 => u
  | 1 => v
  | _ => w

theorem read {e : Expr} (he : Radix.check 3 e = true) {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ value (point u v w) e := by
  apply Radix.sound he
  intro i
  match i with
  | 0 => exact hu
  | 1 => exact hv
  | i + 2 => exact hw

theorem shift₀ {e n d : Expr} {u v w t : ℝ}
    (he : 0 ≤ value (point t v w) (chart e n d))
    (hp : 0 < value (point t v w) d)
    (ht : value (point t v w) n = u * value (point t v w) d) :
    0 ≤ value (point u v w) e := by
  have hh : ∀ i : ℕ, i ≠ 0 → point t v w i = point u v w i := by
    rintro (_|i) hi
    · contradiction
    cases i <;> rfl
  rw [chart,change_spec 0 n d (point u v w) (point t v w) ht hh] at he
  exact nonneg_of_mul_nonneg_left he (pow_pos hp _)

theorem shift₁ {e n d : Expr} {u v w t : ℝ}
    (he : 0 ≤ value (point u t w) (target e n d))
    (hp : 0 < value (point u t w) d)
    (ht : value (point u t w) n = v * value (point u t w) d) :
    0 ≤ value (point u v w) e := by
  have hh : ∀ i : ℕ, i ≠ 1 → point u t w i = point u v w i := by
    rintro (_|(_|i)) hi
    · rfl
    · contradiction
    rfl
  rw [target,change_spec 1 n d (point u v w) (point u t w) ht hh] at he
  exact nonneg_of_mul_nonneg_left he (pow_pos hp _)

end Seal

end
end SPR.N9.Quartet

