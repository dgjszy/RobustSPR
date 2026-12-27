import SPR.N9.Radial.First

/-!
# Check the upper endpoint outside the transition radius
-/
namespace SPR.N9.Radial
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem First.outer : Radix.check 5 (First.check false false) = true := by
  decide +kernel

end
end SPR.N9.Radial
