import SPR.N9.SecondBill.Low

/-!
# Slope signs on the full orthant
-/
namespace SPR.N9.SecondBill
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
theorem Low.rise (l : Bool) : Radix.check 5 (Low.slope l) = true := by
  cases l <;> decide +kernel

end
end SPR.N9.SecondBill
