import RobustSPR.VariableLeading
import RobustSPR.N9
import RobustSPR.Segment
import RobustSPR.Polytope
import RobustSPR.DegreeNecessity

/-!
# Sharp order thresholds for independent closed boxes

The two corollaries spell out the same-numerator and endpoint requirements
using the shared predicate from `RobustSPR.Common`.
-/

namespace SPR.General.Direct

/-- Sharp order thresholds for all independent interval boxes.
The leading coefficient varies in a positive interval in `V` and equals one in `P`. -/
theorem orderClassification (n : ℕ) : (V n ↔ n ≤ 8) ∧ (P n ↔ n ≤ 9) :=
  orderBoundary N9.robustSPR n

/-- A common numerator of the requested degree, including degenerate monic boxes. -/
theorem monicExact {n : ℕ} (hn : n ≤ 9) (K : Box n) (hs : K.Stable) :
    ExactNumerator n K.Contains :=
  ((orderClassification n).2.mpr hn).exact K hs

/-- The corresponding result when the positive leading interval can also vary. -/
theorem variableLeadingExact {n : ℕ} (hn : n ≤ 8) (K : WideBoxes.RawBox n)
    (hs : K.Stable) : ExactNumerator n K.Contains :=
  ((orderClassification n).1.mpr hn).exact K hs

/-- With arbitrary real endpoints, stability also requires the prescribed degree
at every member. The leading coefficient can have either sign. -/
theorem realExactIff (n : ℕ) :
    (∀ K : RealBox n, K.Stable → ExactNumerator n K.Contains) ↔ n ≤ 8 := by
  rw [← (orderClassification n).1, (realEndpoints n).1]
  have h (K : RealBox n) : ExactNumerator n K.Contains ↔ K.Solved :=
    exactNumerator_iff n ⟨_, K.member K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)⟩
  exact ⟨fun f K hs ↦ (h K).mp (f K hs), fun f K hs ↦ (h K).mpr (f K hs)⟩

end SPR.General.Direct
