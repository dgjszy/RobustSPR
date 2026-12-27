import SPR.N9.Crossing.Close
import SPR.N9.EndPair.Inventory

/-!
# All charts after both terminal digits in the reciprocal proof
-/
namespace SPR.N9.Crossing.Inventory

open EndPair.Inventory (entry)

/-- Ordered candidates after witness selection. -/
def tail : List (SPR.N9.Chart × List ℕ) :=
  [(.positive,[0,1,2,3,3,5,5,6,7,8]),
   (.positive,[0,2,2,3,4,5,5,6,6,8]),
   (.positive,[0,2,2,3,3,4,5,6,6,8]),
   (.positive,[0,1,1,3,3,4,5,6,6,7]),
   (.origin,[1,2,2,4,4,5,6,7,7]),
   (.origin,[1,2,2,3,4,5,5,6,7]),
   (.infinity,[1,2,3,3,4,5,6,6,7]),
   (.infinity,[1,1,2,3,4,4,6,6,7])]

set_option maxHeartbeats 48000000 in
/-- Evaluate the cut filter in the kernel, with no external table. -/
theorem witnesses : remaining.map entry = tail := by decide +kernel

theorem count : remaining.length = 8 := by
  rw [← List.length_map (f := entry),witnesses]
  decide

end SPR.N9.Crossing.Inventory
