import SPR.N9.Middle.Group0

/-!
# Four kernel comparisons in chart 1
-/
namespace SPR.N9.Middle
noncomputable section

set_option maxRecDepth 90000

theorem test100 : check 1 false false = true := by decide +kernel

theorem test101 : check 1 false true = true := by decide +kernel

theorem test110 : check 1 true false = true := by decide +kernel

theorem test111 : check 1 true true = true := by decide +kernel
end
end SPR.N9.Middle
