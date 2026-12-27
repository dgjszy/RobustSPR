import SPR.N9.Fold.Transform

/-!
# The four low b price-angle pairs
-/
namespace SPR.N9.Fold
noncomputable section

set_option maxRecDepth 90000

theorem low00 : check false false false = true := by decide +kernel
theorem low01 : check false false true = true := by decide +kernel
theorem low10 : check false true false = true := by decide +kernel
theorem low11 : check false true true = true := by decide +kernel
end
end SPR.N9.Fold
