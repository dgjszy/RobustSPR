import SPR.N8.Fee33.Formula

/-!
# Tests for the short price regions
-/

namespace SPR.N8.Fee33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


set_option maxRecDepth 8000

set_option maxHeartbeats 12000000 in
-- Reduce all coefficient slots for the specified row in the kernel.
theorem small_checked (a b : Bool) : checked (window a) (smallRow a b) = true := by
  cases a <;> cases b <;> decide +kernel

set_option maxHeartbeats 12000000 in
-- Reduce all coefficient slots for the specified row in the kernel.
theorem large_checked : checked triangle largeRow = true := by
  decide +kernel

end
end SPR.N8.Fee33
