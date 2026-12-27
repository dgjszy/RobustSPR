import SPR.N9.Fold.Lower

/-!
# The four upper b pairs including the two quadratic interpolants
-/
namespace SPR.N9.Fold
noncomputable section

set_option maxRecDepth 90000

theorem high00 : check true false false = true := by decide +kernel
theorem high01 : check true false true = true := by decide +kernel
theorem high10 : check true true false = true := by decide +kernel
theorem high11 : check true true true = true := by decide +kernel

theorem checks (hi r l : Bool) : check hi r l = true := by
  cases hi <;> cases r <;> cases l
  · exact low00
  · exact low01
  · exact low10
  · exact low11
  · exact high00
  · exact high01
  · exact high10
  · exact high11
end
end SPR.N9.Fold
