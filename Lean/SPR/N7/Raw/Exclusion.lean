import SPR.N7.Raw.Forward
import SPR.N7.Raw.Reverse

/-!
# Variable-leading septic synthesis from the monic octic theorem

The critical contact list, in either its original orientation or its
actual reversal, gives a prohibited pair of cubic charts.
-/

namespace SPR.N7.Raw

open General General.Regular

/-- A single orientation suffices for the two local algebraic exclusions. -/
theorem exclusion (hp : P 8) (D : Diagram 7) : False := by
  rcases word_or_late D with W | hl
  · exact forward D W
  · obtain ⟨A, W⟩ := oriented D hp hl
    exact forward A W

/-- A common numerator has exact degree seven, including on boxes with
a moving leading coefficient and arbitrary other degenerate intervals. -/
theorem synthesis (hp : P 8) : V 7 := by
  intro K hs
  by_contra hf
  obtain ⟨D⟩ := diagram_of_failure (by decide) hs hf hp
  exact exclusion hp D

end SPR.N7.Raw
