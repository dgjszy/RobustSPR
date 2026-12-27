import SPR.N4.Proper.Cubic
import SPR.N4.Proper.Small

/-!
# A strictly positive common numerator of degree one less
-/

namespace SPR.N4.Proper

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound
open scoped Topology

variable {K : RawBox 4} {a b : ℝ[X]}

/-- No upper or lower bound on widths is needed, even on the leading one. -/
theorem through_four {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 4)
    (L : RawBox n) (hs : L.Stable) :
    ∃ b : ℝ[X], b.natDegree + 1 = n ∧ ∀ a, L.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  interval_cases n
  · exact one hs
  · exact two hs
  · exact three hs
  · exact strict hs

end
end SPR.N4.Proper
