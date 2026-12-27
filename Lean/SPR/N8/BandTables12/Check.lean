import SPR.N8.BandTables12.Formula

/-!
# Exact sign verification with two subintervals in the second band
-/

namespace SPR.N8.BandTables12

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


set_option maxRecDepth 18000

set_option maxHeartbeats 50000000 in
-- Check the cleared polynomial on every adjacent band.
theorem near_checked (hi r : Bool) : RateTables12.check4 (firstTable hi r) = true := by
  cases hi <;> cases r <;> decide +kernel

set_option maxHeartbeats 50000000 in
-- Check the cleared polynomial on every adjacent band.
theorem far_checked (l r h : Bool) : orthant (secondTable l r h) = true := by
  cases l <;> cases r <;> cases h <;> decide +kernel

end
end SPR.N8.BandTables12
