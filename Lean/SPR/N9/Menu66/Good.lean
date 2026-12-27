import SPR.N9.Menu66.Check

/-!
# All eight polynomial tests on unit cubes
-/
namespace SPR.N9.Menu66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
-- The three other tests on the first half.
theorem lower (h j : Bool) : Good (proof false h j) := by
  cases h <;> cases j
  · exact Radix.sound (n := 4) (by decide +kernel)
  · exact Radix.sound (n := 4) (by decide +kernel)
  · exact Radix.sound (n := 4) (by decide +kernel)
  exact top

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
-- The high half uses the extra nonnegative term in the price.
theorem upper (h j : Bool) : Good (proof true h j) := by
  cases h <;> cases j <;> exact Radix.sound (n := 4) (by decide +kernel)

theorem all (big h j : Bool) : Good (proof big h j) := by
  cases big
  · exact lower h j
  exact upper h j

end
end SPR.N9.Menu66
