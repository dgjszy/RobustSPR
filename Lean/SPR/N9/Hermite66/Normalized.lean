import SPR.N9.Hermite66.Checks

/-!
# Reading the coefficient checks over the reals
-/
namespace SPR.N9.Hermite66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

variable (i : Fin 5) (j k : Fin 2) (t : Bool)

private def args (x y d e : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => y
  | 2 => d
  | _ => e

variable {x y d e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d) (he : 0 ≤ e)
include hx hy hd he

private theorem certified (s : Chart) :
    0 ≤ value (args x y d e) (test i j k s t) := by
  apply Radix.sound (passed i j k s t)
  intro n
  match n with
  | 0 => exact hx
  | 1 => exact hy
  | 2 => exact hd
  | n+3 => exact he

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

theorem near : 0 ≤ raw i j k false t (1+x) 1 y d e := by
  have h := certified i j k t hx hy hd he .near
  rw [← Nat.cast_one (R := ℝ)]
  cases t <;> exact h

theorem far : 0 ≤ raw i j k false t 1 (1+x) y d e := by
  have h := certified i j k t hx hy hd he .far
  rw [← Nat.cast_one (R := ℝ)]
  cases t <;> exact h

theorem narrow : 0 ≤ raw i j k true t (5*(1+y)+x) 2 (2*y) d e := by
  have h := certified i j k t hx hy hd he .narrow
  simp only [← Nat.cast_one (R := ℝ), ← Nat.cast_ofNat (R := ℝ)]
  cases t <;> exact h

end
end SPR.N9.Hermite66
