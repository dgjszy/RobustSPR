import SPR.N9.PairCone.Form

/-!
# The base and one-pole tests
-/
namespace SPR.N9.PairCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Split
theorem check_base (b f : Bool) : Good (cone .base b f) := by
  cases b <;> cases f <;> exact Radix.sound (n := 6) (by decide +kernel)

theorem check_one (b f : Bool) : Good (cone .one b f) := by
  cases b <;> cases f <;> exact Radix.sound (n := 6) (by decide +kernel)

end
end SPR.N9.PairCone
