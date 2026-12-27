import SPR.N8.TailPeak.Polys

/-!
# Small parameter check
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

namespace Test

open Mode

theorem narrow0 : checked (box narrow unit) (small narrow 0) = true := by decide +kernel
theorem narrow1 : checked (box narrow unit) (small narrow 1) = true := by decide +kernel
theorem narrow2 : checked (box narrow unit) (small narrow 2) = true := by decide +kernel
theorem narrow3 : checked (box narrow unit) (large narrow) = true := by decide +kernel

end Test

end
end SPR.N8.TailPeak
