import SPR.General.Prescribed.Comparison
import SPR.General.Prescribed.Residue

/-!
# A prescribed real pole detects a persistent obstruction

The criterion is existential on a support. A product failure at even
one prescribed r forces an obstruction at one end. In its absence all
such products are solvable, and the sign at the pole decides solvability
before adjoining the factor.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes Set

noncomputable section

variable {n k : ℕ} {K : RawBox n} {r : ℝ} {S : Finset (Fin (n + 1))}

/-- Failure after adjoining a prescribed stable linear factor. -/
def Fails (S : Finset (Fin (n + 1))) (r : ℝ) : Prop :=
  ∃ K : RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
    ¬ FixedFactor.Solved K (X + C r)

/-- One witness for each given compact family, excluding all its members. -/
def Uniform (S : Finset (Fin (n + 1))) : Prop :=
  ∀ {q : ℕ} {D : Set (RowSpace q)}, IsCompact D → Factors D →
    ∃ K : RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      K.NegativeTests ∧ Excludes K D

theorem Uniform.singleton (h : Uniform S) (hr : 0 < r) :
    ∃ K : RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      K.NegativeTests ∧ ¬ FixedFactor.Solved K (X + C r) := by
  let u := Essential.vec 1 (X + C r)
  have hu : numeratorPoly u = X + C r := Essential.from_vec (by simp)
  have hf : Factors ({u} : Set (RowSpace 1)) := by
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst v
    rw [hu]
    exact ⟨by simp, factor_stable hr⟩
  obtain ⟨K, hs, ht, hn, he⟩ := h isCompact_singleton hf
  exact ⟨K, hs, ht, hn, hu ▸ he _ (Set.mem_singleton u)⟩

theorem no_end (hr : 0 < r) (hs : K.Stable) (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S)
    (he : ¬ EitherEnd S) :
    FixedFactor.Solved K (X + C r) ∧
    (K.Solved ↔ ∃ f, Works K r f ∧ f.eval (-r) ≤ 0) := by
  apply signed_criterion hr hs
  exact or_iff_not_imp_left.mpr fun hf ↦ ((RawBox.no_high hs ht he).mp hf).2

theorem pole_iff (hr : 0 < r) : (Fails S r ↔ EitherEnd S) ∧ (EitherEnd S ↔ Uniform S) := by
  have h₁ : Fails S r → EitherEnd S := by
    rintro ⟨K, hs, ht, hf⟩
    exact Classical.byContradiction fun he ↦ hf (no_end hr hs ht he).1
  have h₂ : EitherEnd S → Uniform S := fun h _ _ ↦ exclude h
  have h₃ : Uniform S → Fails S r := by
    intro h
    obtain ⟨K, hs, ht, _, hf⟩ := h.singleton hr
    exact ⟨K, hs, ht, hf⟩
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩

/-- On a given support, the sign constraint detects every possible failure,
including odd-order failures with both separate directions available. -/
theorem signed_iff (hr : 0 < r) : RawFailsAt S ↔
    ∃ K : RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      K.NegativeTests ∧ ¬ ∃ f, Works K r f ∧ f.eval (-r) ≤ 0 := by
  constructor
  · intro h
    by_cases he : EitherEnd S
    · have hu : Uniform S := (pole_iff hr).2.mp he
      obtain ⟨K, hs, ht, hn, hf⟩ := hu.singleton hr
      exact ⟨K, hs, ht, hn, fun ⟨f, hw, _⟩ ↦ hf (linear_iff.mpr ⟨f, hw⟩)⟩
    have hn : 1 ≤ n := le_trans (by decide) h.necessary.1
    obtain ⟨K, hs, ht, hf⟩ := h
    obtain ⟨J, hj, hu, hw⟩ := RawBox.outer_negative hn hs hf
    have h' i := (hu i).trans (ht i)
    exact ⟨J, hj, h', hw, fun h ↦ Witness.not_tests hj ((no_end hr hj h' he).2.mpr h) hw⟩
  · rintro ⟨K, hs, ht, _, he⟩
    refine ⟨K, hs, ht, fun h ↦ ?_⟩
    obtain ⟨f, hw, hn⟩ := negative_of_solved hr hs h
    exact he ⟨f, hw, hn.le⟩

/-- The same predicate on counts as existence in some even order. -/
theorem even_count (hr : 0 < r) : EvenCount k ↔
    ∃ (n : ℕ) (S : Finset (Fin (n + 1))), S.card = k ∧ Fails S r := by
  constructor
  · rintro ⟨n, hn, S, ht, h⟩
    exact ⟨n, S, ht, (pole_iff hr).1.mpr ((even_iff_high hn).mp h)⟩
  · rintro ⟨n, S, rfl, h⟩
    rcases (pole_iff hr).1.mp h with h | h
    · exact h.even_count
    · simpa using h.even_count

end

end SPR.General.Prescribed
