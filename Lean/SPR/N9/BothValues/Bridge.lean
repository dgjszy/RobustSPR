import SPR.N9.BothValues.Keep
import SPR.N9.BothValues.Envelope
import SPR.N9.BothValues.Pressure

/-!
# Two exact readings of the same width in the two one-ended words
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


open SPR.General

/-- The original or reversed layout pays both prices at the same time. -/
theorem on_chart {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : Relocate.direct d ∨ Relocate.reciprocal d) :
    ∃ B : Layout, 1 ≤ tilt B ∧
      span B * drop B B.O < rise B B.η * (P B-right B.O B.v) ∧
      (right B.d B.v-right B.k B.v)/gap B <
        (1+(B.v-B.u)*right B.k B.v) * (right B.O B.v-fraction B*left B.i B.v) := by
  obtain ⟨B⟩ := h.elim (Relocate.direct_chart R) (Relocate.reciprocal_chart R)
  exact ⟨B,keep B,above B,horizontal B⟩

end
end SPR.N9.BothValues
