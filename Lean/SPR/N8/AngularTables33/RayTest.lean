import SPR.N8.AngularTables33.Rays

/-!
# Tests on the angular margin
-/

namespace SPR.N8.AngularTables33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Reduce all coefficient slots for the specified row in the kernel.
theorem ray_checked (a : Bool) (top : Part) :
    checked (halves false) (rayRow a top) = true ∧
    checked ⟨Small33.unit, ⟨1, 2, 2⟩, ⟨0, 1, 12⟩, Small33.unit⟩ (rayRow a top) = true ∧
    checked ⟨Small33.unit, ⟨1, 2, 2⟩, ⟨1, 12, 12⟩, Small33.unit⟩ (rayRow a top) = true := by
  cases a <;> cases top <;> refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end
end SPR.N8.AngularTables33
