import SPR.N9.SingleLate.Exclude
import SPR.N9.SingleCalc.Cover

/-!
# Removal of both orientations of the 011234456 chart

The covering theorem uses closed bounds on the seven coordinates.
Both physical reductions include all endpoint and coefficient degeneracies
permitted by the original synthesis criterion.
-/

namespace SPR.N9.SingleLate

/-- Neither endpoint orientation with the extra contact in band 2 is possible. -/
theorem single : ¬ FinalFive.Actual FinalFive.atSingle :=
  no_actual SingleCalc.covered

/-- Only the actual 011334566 family remains. -/
theorem free : ¬ SPR.General.P 9 ↔ FinalFive.Actual FinalFive.atFree := by
  rw [WindowProof.ends]
  exact or_iff_right single

/-- Retain the exact ordered inventory in the original physical charts. -/
theorem criterion : ¬ SPR.General.P 9 ↔ ∃ d ∈ remaining, Trim.Witness d :=
  criterion_of SingleCalc.covered

end SPR.N9.SingleLate
