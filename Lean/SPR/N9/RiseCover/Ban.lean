import SPR.N9.RiseCover.Bill
import SPR.N9.RiseCover.Check

/-!
# No simultaneous realization of the scalar bounds and the peak charge

Every real triple in the stipulated domain selects a terminal cell.
The charge contradicts every alternative certified for that cell.
-/

namespace SPR.N9.RiseCover

/-- The upper bound on the early bill is incompatible with the strict
lower bound furnished by the peak, for the full scalar domain. -/
theorem impossible (s : State) (q : Charge s) : False := by
  obtain ⟨b,hb,hr⟩ := select closed_test s.domain
  exact Inside.impossible (s := s) hb q hr

end SPR.N9.RiseCover
