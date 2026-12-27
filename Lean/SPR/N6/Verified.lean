import SPR.N6.Synthesis.UpperRatioTails
import SPR.N6.Synthesis.Remaining
import SPR.N6.Synthesis.HighEndpoint
import SPR.N6.Construction.EndpointFrequency
import SPR.N6.Construction.OuterPolynomial
import SPR.N6.Preliminaries.RatioEndpoint
import SPR.N6.Algebra.Bernstein
import SPR.N6.Construction.TailCoordinates
import SPR.N6.Algebra.IndexedCoefficientCheck
import SPR.N6.Algebra.Tail.LowZeroObstruction
import SPR.N6.Construction.HighFrequency
import SPR.N6.Algebra.Tail.NonnegativeTerms

/-!
# Verified sextic synthesis and earlier box subclasses

The full theorem uses both upper-ratio quadratic signs, plus the fixed-even
construction. The other imports expose the independent reductions and subclasses.
-/
