import SPR.N5.Definitions.Frequency
import SPR.Common.Transport

/-!
# The quintic theorem in the general coefficient convention

The quintic library enumerates the lower coefficients in descending
order. The general library enumerates them in ascending order. The same
numerator and frequency predicate are transported without a rescaling.
-/

namespace SPR.N5.Direct

open General Polynomial

private def quintic (c : Fin 5 → ℝ) : Poly5 := ⟨c 4, c 3, c 2, c 1, c 0⟩

private theorem quintic_eq (c : Fin 5 → ℝ) : (quintic c).toPoly = monicPoly c := by
  simp [quintic, Poly5.toPoly, monicPoly, Fin.sum_univ_succ]
  ring

/-- A direct conversion of the exact quintic statement. -/
theorem general_of_quintic (h : RobustSPRStatement) : General.P 5 := by
  intro K hs
  let B : Box5 := ⟨quintic K.lower, quintic K.upper, K.ordered 4, K.ordered 3,
    K.ordered 2, K.ordered 1, K.ordered 0⟩
  have hm (c : Fin 5 → ℝ) :
      B.Contains (quintic c) ↔ ∀ i, K.lower i ≤ c i ∧ c i ≤ K.upper i := by
    constructor
    · rintro ⟨l4, h4, l3, h3, l2, h2, l1, h1, l0, h0⟩ i
      fin_cases i
      · exact ⟨l0, h0⟩
      · exact ⟨l1, h1⟩
      · exact ⟨l2, h2⟩
      · exact ⟨l3, h3⟩
      · exact ⟨l4, h4⟩
    · intro hc
      exact ⟨(hc 4).1, (hc 4).2, (hc 3).1, (hc 3).2, (hc 2).1, (hc 2).2,
        (hc 1).1, (hc 1).2, hc 0⟩
  exact transport_monic K hs quintic Poly5.toPoly B.Contains
    (fun a ↦ ⟨![a.a5, a.a4, a.a3, a.a2, a.a1], rfl⟩) quintic_eq hm (h B)

end SPR.N5.Direct
