import SPR.N9.SecantPins.ThreeTerms

/-!
# Simultaneous necessary tests at three upper roots and one intervening root
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

/-- The tests refer to one layout. They do not assert realizability of a projected pair. -/
structure Conditions : Prop extends Checks C where
  terminal : demand C * load C < pressure C * ((jointCap C)^2 * toEnd C C.y)
  crossing : 2*(C.F false).eval C.K <
    (C.v-C.K)^2 * height C * (C.F true).eval C.K
  interior : thirdDemand C * thirdLoad C < pressure C * (thirdCap C)^2

theorem conditions : Conditions C :=
  ⟨checks C,improved C,curvature C,third C⟩

open SPR.General Bands

/-- A realization in either orientation supplies a single layout for all tests. -/
theorem both_conditions {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : Relocate.direct d ∨ Relocate.reciprocal d) : ∃ B : Layout, Conditions B := by
  obtain ⟨B,_⟩ := both R h
  exact ⟨B,conditions B⟩

end
end SPR.N9.SecantPins
