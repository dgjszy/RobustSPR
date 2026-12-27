import SPR.N6.Definitions.Frequency
import SPR.Common.Transport

/-!
# The sextic statement in increasing coefficient order

Transfer the exact monic sixth-order theorem to the general notation
so that it can be applied to the two lifts of a raw quintic.
-/

namespace SPR.N6.Direct

open General Polynomial

private def sextic (c : Fin 6 → ℝ) : Poly6 := ⟨c 5, c 4, c 3, c 2, c 1, c 0⟩

private theorem sextic_eq (c : Fin 6 → ℝ) : (sextic c).toPoly = monicPoly c := by
  simp [sextic, Poly6.toPoly, monicPoly, Fin.sum_univ_succ]
  ring

/-- All six endpoints and all finite frequencies are preserved. -/
theorem general_of_sextic (h : RobustSPRStatement) : General.P 6 := by
  intro K hs
  let B : Box6 := ⟨sextic K.lower, sextic K.upper, K.ordered 5, K.ordered 4, K.ordered 3,
    K.ordered 2, K.ordered 1, K.ordered 0⟩
  have hm (c : Fin 6 → ℝ) :
      B.Contains (sextic c) ↔ ∀ i, K.lower i ≤ c i ∧ c i ≤ K.upper i := by
    constructor
    · rintro ⟨l5, h5, l4, h4, l3, h3, l2, h2, l1, h1, l0, h0⟩ i
      fin_cases i
      · exact ⟨l0, h0⟩
      · exact ⟨l1, h1⟩
      · exact ⟨l2, h2⟩
      · exact ⟨l3, h3⟩
      · exact ⟨l4, h4⟩
      · exact ⟨l5, h5⟩
    · intro hc
      exact ⟨(hc 5).1, (hc 5).2, (hc 4).1, (hc 4).2, (hc 3).1, (hc 3).2,
        (hc 2).1, (hc 2).2, (hc 1).1, (hc 1).2, hc 0⟩
  exact transport_monic K hs sextic Poly6.toPoly B.Contains
    (fun a ↦ ⟨![a.a6, a.a5, a.a4, a.a3, a.a2, a.a1], rfl⟩) sextic_eq hm (h B)

end SPR.N6.Direct
