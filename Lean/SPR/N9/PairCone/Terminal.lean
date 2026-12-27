import SPR.N9.PairCone.Form

/-!
# Both orientations with a distant last root
-/
namespace SPR.N9.PairCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

open Split
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem twoRight : Good (cone .two true false) := by
  exact sound (n := 6) (t := .cut 1 1 1 .ok .ok) (by decide +kernel)

theorem regularLeft : Good (cone .two false true) := by
  exact sound (n := 6) (t := .cut 1 1 1 .ok .ok) (by decide +kernel)

theorem regularRight : Good (cone .two true true) := by
  exact sound (n := 6) (t := .cut 1 1 2 .ok (.cut 1 1 1 .ok .ok)) (by decide +kernel)

end
end SPR.N9.PairCone
