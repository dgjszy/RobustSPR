import SPR.N9.LowJet.Rows

/-!
# Kernel sign verification of the four weighted sums
-/
namespace SPR.N9.LowJet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


set_option maxRecDepth 90000

theorem test₀ : row₀.test = true := by decide +kernel
theorem test₁ : row₁.test = true := by decide +kernel
theorem test₂ : row₂.test = true := by decide +kernel
theorem test₃ : row₃.test = true := by decide +kernel
end
end SPR.N9.LowJet
