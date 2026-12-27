import SPR.N9.PairCone.Form

/-!
# The repeated first node with an arbitrary pole spacing
-/
namespace SPR.N9.PairCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Split
theorem twoLeft : Good (cone .two false false) := by
  exact sound (n := 6) (t := .cut 1 1 1 .ok .ok) (by decide +kernel)

end
end SPR.N9.PairCone
