import SPR.N9.BothValues.Close
import SPR.N9.EndPair.Inventory

/-!
# Full chart-sensitive lists after the joint price comparison
-/
namespace SPR.N9.BothValues.Inventory

open EndPair.Inventory (entry)

/-- The common suffix, including the actual chart in the four one-ended cases. -/
def tail : List (SPR.N9.Chart × List ℕ) :=
  [(.positive,[0,1,2,3,3,5,5,6,7,8]),
   (.positive,[0,2,2,3,4,5,5,6,6,8]),
   (.positive,[0,2,2,3,3,4,5,6,6,8]),
   (.positive,[0,1,2,3,3,4,4,6,6,8]),
   (.positive,[0,2,2,3,4,5,5,6,6,7]),
   (.positive,[0,1,1,3,3,4,5,6,6,7]),
   (.origin,[1,2,2,4,4,5,6,7,7]),
   (.origin,[1,2,2,3,4,5,5,6,7]),
   (.infinity,[1,2,3,3,4,5,6,6,7]),
   (.infinity,[1,1,2,3,4,4,6,6,7])]

set_option maxHeartbeats 48000000 in
-- Check the full sequence of cuts before the limiting selection.
/-- Twelve physical words. -/
theorem physical : exclusion.remaining.map entry =
    EndPair.Inventory.first :: (.positive,[0,2,2,3,4,5,5,6,7,8]) :: tail := by decide +kernel

set_option maxHeartbeats 48000000 in
-- Check the full sequence with the one extra model test.
/-- Eleven limit candidates. -/
theorem witnesses : remaining.map entry = EndPair.Inventory.first :: tail := by decide +kernel

theorem counts : exclusion.remaining.length = 12 ∧ remaining.length = 11 := by
  rw [← List.length_map (f := entry),physical,← List.length_map (f := entry)
    (as := remaining),witnesses]
  decide

end SPR.N9.BothValues.Inventory
