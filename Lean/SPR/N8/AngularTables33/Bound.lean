import SPR.N8.AngularTables33.Index

/-!
# Checking all three control coefficients on both intervals
-/

namespace SPR.N8.AngularTables33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Reduce all coefficient slots for the specified row in the kernel.
theorem zero_checked (h : Bool) : checked (region h) (rows h).1 = true := by
  cases h <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Reduce all coefficient slots for the specified row in the kernel.
theorem one_checked (h : Bool) : checked (region h) (rows h).2.2 = true := by
  cases h <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Reduce all coefficient slots for the specified row in the kernel.
theorem middle_checked (h : Bool) : checked (region h) (rows h).2.1 = true := by
  cases h <;> decide +kernel

end
end SPR.N8.AngularTables33
