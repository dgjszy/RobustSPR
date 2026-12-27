import SPR.N5.Synthesis.RootBandNumerator
import SPR.N5.Definitions.GeneralBox

/-!
# Quintic synthesis by nested quadratic envelopes
-/

namespace SPR.N5.Direct
noncomputable section

/-- Robust strictly positive-real synthesis for every real monic quintic interval
box, including degenerate intervals. The numerator has exact degree five, and
strict positivity holds at every real frequency for every denominator in the box. -/
theorem robustSPR : RobustSPRStatement := synthesis_from_root_bands

end
end SPR.N5.Direct
