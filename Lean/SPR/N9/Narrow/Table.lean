import SPR.N9.Narrow.First

/-!
# Eight remaining coefficient tests without subdivision
-/

namespace SPR.N9.Narrow

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone SplitGain.Cap

namespace Price

set_option maxRecDepth 90000

theorem test02 : test 0 3 2 3 1 = true := by decide +kernel

theorem test03 : test 0 3 3 4 0 = true := by decide +kernel

theorem test04 : test 0 3 4 5 0 = true := by decide +kernel

theorem test12 : test 1 1 2 1 0 = true := by decide +kernel

theorem test13 : test 1 1 3 2 0 = true := by decide +kernel

theorem test14 : test 1 1 4 3 0 = true := by decide +kernel

theorem test15 : test 1 1 5 4 0 = true := by decide +kernel

theorem test16 : test 1 1 6 5 0 = true := by decide +kernel

end Price

end
end SPR.N9.Narrow

