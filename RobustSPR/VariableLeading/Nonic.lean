import RobustSPR.VariableLeading.Quintic
import SPR.N9.FreeLeading.Exclusion
import SPR.N9.Separated.Classification

/-!
# Degree nine with a variable leader and separated scales
-/

namespace SPR.N9.Direct

open General.WideBoxes Separated

/-- Two stable quintic blocks sharing positions 4 and 5. The template stays
fixed as the frequency scales separate. Failure arbitrarily close to scale
zero is possible exactly for the supersets of the six displayed positions. -/
theorem separatedPositions (S : Finset (Fin 10)) :
    (∃ K : RawBox 9, support K = S ∧ (low K).Stable ∧ (high K).Stable ∧ Recurs K) ↔
      ({0, 1, 4, 5, 8, 9} : Finset (Fin 10)) ⊆ S := by
  constructor
  · rintro ⟨K, rfl, hl, hh, hf⟩
    exact required N5.Direct.variableLeading hl hh hf
  intro hs
  obtain ⟨hm,hl,hh,hp⟩ := realizes hs
  exact ⟨_,hm,hl,hh,hp.recurs⟩

/-- Every fixed template missing any required position admits one exact
nonic numerator for each sufficiently small positive scale. -/
theorem separatedSuccess {K : RawBox 9} (hl : (low K).Stable) (hh : (high K).Stable)
    (hm : ¬ core ⊆ support K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, ∀ hp : 0 < h, h < δ → (family K hp).Solved :=
  missing N5.Direct.variableLeading hl hh hm

end SPR.N9.Direct

namespace SPR.N9.FreeLeading

/-- Every support containing powers 0, 1, 4, 5, 8, 9 occurs in an independent
strictly Hurwitz nonic box with no common numerator of the original degree.
This statement allows variation of the leading coefficient. -/
theorem counterexample (S : Finset (Fin 10)) (hS : seed ⊆ S) :
    (box S).Stable ∧ (∀ i, (box S).lower i < (box S).upper i ↔ i ∈ S) ∧
      ¬ ∃ b : Polynomial ℝ, b.natDegree = 9 ∧
        ∀ a, (box S).Contains a → ∀ w : ℝ, 0 < General.ratioRe a b w := by
  refine ⟨stable S, fun i ↦ ?_, ?_⟩
  · rw [support, Finset.union_eq_right.mpr hS]
  · rintro ⟨b, hd, hs⟩
    exact excludes S b hd.le hs

/-- All five counts occur. Coordinates outside the chosen support have zero width. -/
theorem counterexample_of_count {k : ℕ} (hl : 6 ≤ k) (hu : k ≤ 10) :
    ∃ S : Finset (Fin 10), S.card = k ∧ 9 ∈ S ∧
      ∃ K : General.WideBoxes.RawBox 9, K.Stable ∧
        (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
        ¬ ∃ b : Polynomial ℝ, b.natDegree = 9 ∧
          ∀ a, K.Contains a → ∀ w : ℝ, 0 < General.ratioRe a b w := by
  have hseed : seed.card = 6 := by decide
  obtain ⟨S, hs, _, hk⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ seed)
    (hseed.le.trans hl) (by simpa using hu)
  exact ⟨S, hk, hs (by decide), box S, counterexample S hs⟩

end SPR.N9.FreeLeading
