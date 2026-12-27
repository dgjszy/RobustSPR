import SPR.N9.HighBill.Form

/-!
# A single positive multiplier for the longer chain at the lower endpoint
-/
namespace SPR.N9.HighBill
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem check (two lower : Bool) : Radix.check 5 (source two lower) = true := by
  cases two <;> cases lower <;> decide +kernel

def inputs (D i t R j : ℝ) : ℕ → ℝ
  | 0 => D
  | 1 => i
  | 2 => t
  | 3 => R
  | _ => j

theorem normalized (two lower : Bool) {D i t R j : ℝ}
    (hd : 0 ≤ D) (hi : 0 ≤ i) (ht : 0 ≤ t) (hr : 0 ≤ R) (hj : 0 ≤ j) :
    0 ≤ raw two lower 1 D i t R j := by
  have he := Radix.sound (check two lower) (inputs D i t R j)
    (by intro n; unfold inputs; split <;> assumption)
  rw [← Nat.cast_one (R := ℝ)]
  cases two <;> cases lower
  · exact he
  · exact he
  · exact he
  apply nonneg_of_mul_nonneg_right _ (show 0 < (↑(1 : ℕ) + D + t * (t + R + j) : ℝ)
    by positivity)
  exact he

end
end SPR.N9.HighBill
