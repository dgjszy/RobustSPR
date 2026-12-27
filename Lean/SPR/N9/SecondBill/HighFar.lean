import SPR.N9.SecondBill.Guard
import SPR.N9.SecondBill.High

/-!
# Check the reduced outer chart at the lower endpoint
-/
namespace SPR.N9.SecondBill
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

-- The heartbeat budget includes evaluation of the common-factor arithmetic.
set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
theorem High.far : Pack.guarded false ⟨2,6,3,1⟩ = true := by
  decide +kernel

end
end SPR.N9.SecondBill
