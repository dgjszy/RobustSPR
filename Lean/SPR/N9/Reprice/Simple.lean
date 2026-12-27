import SPR.N9.Reprice.Form

/-!
# The first two tests at both nodes
-/
namespace SPR.N9.Reprice
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

-- The coefficient certificates encode all gap degrees by mixed radix.
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Split
theorem check_base (b : Bool) : Good (cone .base b) := by
  cases b <;> exact Radix.sound (n := 6) (by decide +kernel)

theorem check_one (b : Bool) : Good (cone .one b) := by
  cases b <;> exact Radix.sound (n := 6) (by decide +kernel)

end
end SPR.N9.Reprice
