import SPR.N9.PairCone.Domain
import SPR.N9.PairCone.Simple
import SPR.N9.PairCone.NearLeft
import SPR.N9.PairCone.Terminal

/-!
# Terminal comparisons at unit normalization
-/
namespace SPR.N9.PairCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

theorem good (l : Lane) (b f : Bool) : Split.Good (cone l b f) := by
  cases l with
  | base => exact check_base _ _
  | one => exact check_one _ _
  | two =>
    cases f <;> cases b
    · exact twoLeft
    · exact twoRight
    · exact regularLeft
    · exact regularRight

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem normalized (l : Lane) (b f : Bool) {D t w r j I : ℝ}
    (hd : 0 ≤ D) (ht : 0 ≤ t) (hw : 0 ≤ w) (hr : 0 ≤ r) (hj : 0 ≤ j) (hi : 0 ≤ I)
    (hs : 2*(r+j) < 1+2*(t+w)) :
    0 ≤ raw l b f 1 D t w r j I := by
  have he := transport (good l b f) hd ht hw hr hj hi hs
  rw [← Nat.cast_one (R := ℝ)]
  cases b <;> cases f <;> cases l <;> exact he

end
end SPR.N9.PairCone
