import SPR.N5.Block.SixRows
import SPR.N5.FixedFourth.Consequences
import SPR.General.TwoMembers.Parity
import SPR.General.ContactAxes

/-!
# Exact minimum for the lower quintic obstruction

Any two moving coefficients permit a strict quartic. A three - coordinate
box excludes even weak nonzero quartics. The two endpoint conditions
and the parity condition are necessary for failure of strict synthesis.
-/

namespace SPR.N5.Block

open Polynomial General General.WideBoxes

variable {K : RawBox 5}

/-- Failure of a strict quartic forces two specified entries and an odd entry. -/
theorem necessary (hs : K.Stable)
    (hf : ¬ ∃ b : ℝ[X], b.natDegree = 4 ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) :
    K.lower 0 < K.upper 0 ∧ K.lower 4 < K.upper 4 ∧
      ∃ i : Fin 6, i.val % 2 = 1 ∧ K.lower i < K.upper i := by
  refine ⟨(K.ordered 0).lt_of_ne ?_, (K.ordered 4).lt_of_ne ?_, ?_⟩
  · intro h
    obtain ⟨b, hd, hb, _⟩ := Proper.bottomFixed hs h
    exact hf ⟨b, hd, fun a ha ↦ (hb a ha).2⟩
  · intro h
    obtain ⟨b, hd, hb, _⟩ := FixedFourth.fourthFixed hs h
    exact hf ⟨b, hd, fun a ha ↦ (hb a ha).2⟩
  · by_contra! h
    have ho (i : Fin 6) (hi : i.val % 2 = 1) := (K.ordered i).antisymm (h i hi)
    obtain ⟨b, hd, hb⟩ := RawBox.proper_parity (by decide) hs (.inr ho)
    exact hf ⟨b, by omega, hb⟩

/-- The lower bound is for strict finite-frequency positivity. -/
theorem two (S : Finset (Fin 6)) (hc : S.card ≤ 2) (hs : K.Stable)
    (hm : ∀ i, K.lower i < K.upper i → i ∈ S) :
    ∃ b : ℝ[X], b.natDegree = 4 ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  by_contra hf
  obtain ⟨h₀, h₄, i, hi, hw⟩ := necessary hs hf
  have he : ({0, 4, i} : Finset (Fin 6)) ⊆ S := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact hm _ h₀
    · exact hm _ h₄
    · exact hm _ hw
  have h := (Finset.card_le_card he).trans hc
  revert h
  fin_cases i <;> first | decide | simp at hi

/-- The upper bound excludes every nonzero polynomial of actual degree at most four. -/
theorem excludes (b : ℝ[X]) (hb : b ≠ 0) (hd : b.natDegree ≤ 4) :
    ∃ a, box.Contains a ∧ ∃ w : ℝ, ratioRe a b w < 0 := by
  by_contra! h
  exact hb (trivial hd (fun a ha ↦ pairing_nonneg (stable _ ha) (h a ha)))

end SPR.N5.Block
