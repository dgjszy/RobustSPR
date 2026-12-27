import SPR.N9.Narrow.Form

/-!
# Kernel check for the lower corner with three pairs
-/

namespace SPR.N9.Narrow

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone SplitGain.Cap

namespace Price

set_option maxRecDepth 90000
theorem first : test 0 3 1 2 4 = true := by decide +kernel

end Price

end
end SPR.N9.Narrow

