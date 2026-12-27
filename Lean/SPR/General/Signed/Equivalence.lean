import SPR.General.Signed.Box
import SPR.General.Lift.Counts

/-!
# Removing the orientation convention without changing support

Under the original stability and order conditions all leading signs
agree. Negating the entire family if necessary gives a positive box.
The same sign is used on the numerator at every frequency.
-/

namespace SPR.General

open Polynomial WideBoxes

variable {n : ℕ}

namespace RealBox

variable {K : RealBox n}

/-- Choose one global sign. The normalized numerator is the original
one or its negative, with no denominator-dependent choice. -/
theorem Stable.normalize (hs : K.Stable) :
    ∃ J : RawBox n, ∃ d : Bool, J.Stable ∧
      (∀ i, K.lower i < K.upper i ↔ J.lower i < J.upper i) ∧
      (K.Solved ↔ J.Solved) ∧
      ∀ b : ℝ[X], K.Works b ↔
        ∀ p, J.Projective p → ∀ w : ℝ, 0 < ratioRe p (if d then -b else b) w := by
  rcases hs.sign with hp | hn
  · let J : RawBox n := ⟨K.lower, K.upper, hs.positive hp, K.ordered⟩
    have he : ofRaw J = K := rfl
    refine ⟨J, false, ofRaw_stable.mp (he.symm ▸ hs), fun _ ↦ Iff.rfl,
      he ▸ ofRaw_solved (J := J), fun b ↦ ?_⟩
    rw [← he, ← J.ratio_iff_projective]
    simp only [Works, ofRaw_mem, Bool.false_eq_true, if_false]
  · let J : RawBox n := ⟨K.opposite.lower, K.opposite.upper,
      hs.opposite.positive (neg_pos.mpr hn), K.opposite.ordered⟩
    have he : ofRaw J = K.opposite := rfl
    refine ⟨J, true, ofRaw_stable.mp (he.symm ▸ hs.opposite),
      fun i ↦ (K.support_opposite i).symm,
      solved_opposite.symm.trans (ofRaw_solved (J := J)), fun b ↦ ?_⟩
    rw [← works_opposite, ← J.ratio_iff_projective]
    change (ofRaw J).Works (-b) ↔ _
    simp only [Works, ofRaw_mem, if_true]

/-- The original universal statement with no endpoint sign convention. -/
theorem universal (n : ℕ) : V n ↔ ∀ K : RealBox n, K.Stable → K.Solved := by
  constructor
  · intro hv K hs
    obtain ⟨J, _, hj, _, he, _⟩ := hs.normalize
    exact he.mpr (hv J hj)
  · exact fun h J hs ↦ ofRaw_solved.mp (h (ofRaw J) (ofRaw_stable.mpr hs))

/-- The exact set of active powers is preserved in both directions. -/
theorem failure (S : Finset (Fin (n + 1))) :
    RawFailsAt S ↔ ∃ K : RealBox n, K.Stable ∧
      (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧ ¬ K.Solved := by
  constructor
  · rintro ⟨J, hs, ht, hf⟩
    exact ⟨ofRaw J, ofRaw_stable.mpr hs, ht, mt ofRaw_solved.mp hf⟩
  · rintro ⟨K, hs, ht, hf⟩
    obtain ⟨J, _, hj, hu, he, _⟩ := hs.normalize
    exact ⟨J, hj, fun i ↦ (hu i).symm.trans (ht i), mt he.mpr hf⟩

end RealBox
end SPR.General
