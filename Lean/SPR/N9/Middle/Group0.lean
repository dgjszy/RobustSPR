import SPR.N9.Middle.Weights

/-!
# Four kernel comparisons in chart 0
-/
namespace SPR.N9.Middle
noncomputable section

set_option maxRecDepth 90000

theorem test000 : check 0 false false = true := by decide +kernel

theorem test001 : check 0 false true = true := by decide +kernel

theorem test010 : check 0 true false = true := by decide +kernel

theorem test011 : check 0 true true = true := by decide +kernel
end
end SPR.N9.Middle
