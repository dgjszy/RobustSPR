import SPR.N7.EndpointCertificate.ZeroWidthPackedClosure
import SPR.N7.EndpointCertificate.ZeroWidthUpperLeftChecks

/-!
# Both actual comparisons in the upper-left chart

The determinant and either of its two forced signs share the same
local physical point. The two checked pairs fill the entire closed
local chart, subject to its actual open-amplitude constraints.
-/

namespace SPR.N7.EndpointCertificate

/-- Both zero-width alternatives have their corresponding upper-left certificate. -/
theorem zeroWidth_upperLeft_both_checked (o : ZeroWidthPair) :
    ZeroWidthPackedChartChecked o .upperLeft := by
  cases o
  · exact ⟨_, _, zeroWidthChartUpperLeftDeterminant_represented,
      zeroWidthChartUpperLeftAffineConstant_represented, zeroWidthUpperLeftAffineConstant_packed⟩
  · exact ⟨_, _, zeroWidthChartUpperLeftDeterminant_represented,
      zeroWidthChartUpperLeftHalfDistance_represented, zeroWidthUpperLeftHalfDistance_packed⟩

end SPR.N7.EndpointCertificate
