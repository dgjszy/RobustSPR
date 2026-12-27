import SPR.N8.Small33.Coefficients

/-!
# The eight polynomial checks on the short interval
-/

namespace SPR.N8.Small33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


set_option maxRecDepth 8000

set_option maxHeartbeats 12000000 in
-- Reduce all coefficient slots for the specified row in the kernel.
/-- Both price branches, on both sides of U = 2/5. -/
theorem finite_checked (a : Bool) :
    checked left (finiteRow a) = true ∧ checked right (finiteRow a) = true := by
  cases a <;> constructor <;> decide +kernel

set_option maxHeartbeats 12000000 in
-- Reduce all coefficient slots for the specified row in the kernel.
/-- Both price branches at both possible endpoints of the last root. -/
theorem flat_checked (a b : Bool) : checked cube (flatRow a b) = true := by
  cases a <;> cases b <;> decide +kernel

end
end SPR.N8.Small33
