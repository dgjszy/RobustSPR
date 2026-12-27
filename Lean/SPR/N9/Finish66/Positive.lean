import SPR.N9.Finish66.Check

/-!
# A strict comparison on all faces of the box
-/
namespace SPR.N9.Finish66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
theorem high : Good (table .high) :=
  Radix.sound (n := 5) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
theorem zero : Good (table .zero) :=
  Radix.sound (n := 5) (by decide +kernel)

theorem checks (s : Sign) : Good (table s) := by
  cases s
  · exact low
  · exact high
  · exact zero

end
end SPR.N9.Finish66
