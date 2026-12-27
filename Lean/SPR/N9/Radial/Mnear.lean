import SPR.N9.Radial.Moving

/-!
# A signed coefficient check inside the transition radius
-/
namespace SPR.N9.Radial
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

-- The mixed-radix expansion checks all five symbolic parameters at once.
set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
theorem Moving.near : Radix.check 5 (Moving.check true true) = true := by
  decide +kernel

end
end SPR.N9.Radial
