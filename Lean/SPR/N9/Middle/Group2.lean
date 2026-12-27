import SPR.N9.Middle.Group1

/-!
# Four kernel comparisons in chart 2
-/
namespace SPR.N9.Middle
noncomputable section

set_option maxRecDepth 90000

theorem test200 : check 2 false false = true := by decide +kernel

theorem test201 : check 2 false true = true := by decide +kernel

theorem test210 : check 2 true false = true := by decide +kernel

theorem test211 : check 2 true true = true := by decide +kernel
end
end SPR.N9.Middle
