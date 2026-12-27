import DegreeNecessity.Result
import DegreeNecessity.QuinticCounterexample

/-!
# Sharp numerator degree in orders five and six
-/

/-- An explicit full-width stable sextic box has the fixed sextic SPR numerator
of `DegreeNecessity.Basic` but no nonzero weak positive-real numerator of degree
at most five. The complete conjunction is `DegreeNecessity.Statement`. -/
theorem SPR.DegreeNecessity.sextic_counterexample : SPR.DegreeNecessity.Statement :=
  SPR.DegreeNecessity.counterexample
