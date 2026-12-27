import SPR.N9.Short66.Seven

/-!
# The other three small-v inequalities
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
-- Mixed-radix evaluation includes the multiplier on the physical pole.
theorem sevenBottom : Good (test .seven false) :=
  Radix.sound (n := 5) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
-- The short window with threshold 5/6 permits the entire range of ℓ.
theorem sixTop : Good (test .six true) :=
  Radix.sound (n := 5) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
-- Same box at the opposite value of the constant-term weight.
theorem sixBottom : Good (test .six false) :=
  Radix.sound (n := 5) (by decide +kernel)

theorem allGood (s : Zone) (t : Bool) : Good (test s t) := by
  cases s <;> cases t
  · exact sevenBottom
  · exact sevenTop
  · exact sixBottom
  · exact sixTop

end
end SPR.N9.Short66
