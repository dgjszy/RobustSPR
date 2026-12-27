import SPR.N9.Short66.Chart

/-!
# The upper vertex of the first short-window comparison
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
-- Check all mixed-radix digits of the homogenized inequality.
theorem sevenTop : Good (test .seven true) :=
  Radix.sound (n := 5) (by decide +kernel)

end
end SPR.N9.Short66
