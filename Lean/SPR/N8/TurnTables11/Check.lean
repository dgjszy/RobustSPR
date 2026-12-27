import SPR.N8.TurnTables11.Formula

/-!
# Sign verification of the two branches in three short boxes and one ray
-/

namespace SPR.N8.TurnTables11

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


set_option maxRecDepth 18000

/- Both choices of the floor are checked in every subinterval. -/
set_option maxHeartbeats 60000000 in
-- Check both floor branches after all rational substitutions.
theorem short_checked (a u t : Bool) : orthant (firstTable a u t) = true := by
  cases a <;> cases u <;> cases t <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check both floor branches after all rational substitutions.
theorem long_checked (a : Bool) : orthant (secondTable a) = true := by
  cases a <;> decide +kernel

end
end SPR.N8.TurnTables11
