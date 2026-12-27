import SPR.N9.Raised.Signs

/-!
# Kernel verification for each of the two b intervals and each price
-/
namespace SPR.N9.Raised
noncomputable section

set_option maxRecDepth 90000

theorem row000 : check false false 0 = true := by decide +kernel

theorem row001 : check false false 1 = true := by decide +kernel

theorem row002 : check false false 2 = true := by decide +kernel

theorem row003 : check false false 3 = true := by decide +kernel

theorem row012 : check false true 2 = true := by decide +kernel

theorem row013 : check false true 3 = true := by decide +kernel

theorem row100 : check true false 0 = true := by decide +kernel

theorem row101 : check true false 1 = true := by decide +kernel

theorem row102 : check true false 2 = true := by decide +kernel

theorem row103 : check true false 3 = true := by decide +kernel

theorem row112 : check true true 2 = true := by decide +kernel

theorem row113 : check true true 3 = true := by decide +kernel
end
end SPR.N9.Raised
