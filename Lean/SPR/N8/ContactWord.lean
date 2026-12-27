import SPR.N8.PhysicalChart
import SPR.N8.WordCatalogue

/-!
# From an octic failure to an actual word in the finite catalogue

The selected word specifies every positive row of the same physical witness.
The root bands and the positive contact counts refer to the original box.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

namespace PhaseChart

variable {K : Box 8} {b : ℝ[X]} {k : PhaseChart} {p q : ℕ}
  {T : FiniteContactWitness K b} {B : ReferencePhase b}

/-- Precise interpretation of a cut pair. No hypothesis is made about
unselected contacts, the order of contact, or strictly positive single widths. -/
structure Realizes (T : FiniteContactWitness K b) (B : ReferencePhase b)
    (k : PhaseChart) (p q : ℕ) : Prop extends k.Matches T where
  legal : k.Legal p q
  cells : ∀ i : Fin k.rows, phaseCell (B.angle (T.frequency (k.rowIndex i))) = k.cell p q i

theorem Realizes.word_eq (h : Realizes T B k p q) :
    k.word p q = List.ofFn (fun i ↦ phaseCell (B.angle (T.frequency (k.rowIndex i)))) := by
  apply List.ext_getElem
  · simp [word]
  · intro i hi hj
    simp only [word, List.getElem_map, List.getElem_range, List.getElem_ofFn, h.cells]

private theorem list_ofFn_filter_length {α : Type*} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter fun i ↦ p (f i) = true).card := by
  let l : List (Fin n) := List.ofFn id
  have hl : l.map f = List.ofFn f := by simp [l, List.map_ofFn]
  have hn : l.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hf : l.toFinset = Finset.univ := by
    ext i
    simp [l, List.mem_ofFn]
  rw [← hl, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup (hn.filter _),
    List.toFinset_filter, hf]
  rfl

theorem Realizes.count_eq (h : Realizes T B k p q) (j : ℕ) :
    k.count p q j = ((finiteContactIndices b).filter
      (fun i ↦ phaseCell (B.angle (T.frequency i)) % 4 = j)).card := by
  rw [count, h.word_eq, list_ofFn_filter_length, ← Finset.card_image_of_injective _
    k.rowIndex_strictMono.injective, h.indices]
  congr 1
  ext i
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, rfl⟩, ht⟩
  · rintro ⟨⟨t, rfl⟩, ht⟩
    exact ⟨t, ht, rfl⟩

/-- The predicted physical source cell, indexed from the first positive contact. -/
def source (k : PhaseChart) (p q i : ℕ) : ℕ :=
  if k.up i then k.cell p q i + 1 else k.cell p q i - 1

variable (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  {T : FiniteContactWitness K (numeratorPoly D.weak)} {B : ReferencePhase (numeratorPoly D.weak)}

include hs hf

/-- Only actual witnesses are used to exclude excess corner counts. -/
theorem Realizes.candidate (h : Realizes T B k p q) : (p,q) ∈ k.candidates := by
  apply mem_candidates.mpr
  refine ⟨h.legal, fun j _ ↦ ?_⟩
  rw [h.count_eq, capacity, ← h.loss]
  exact T.card_quadrant_le hs hf D B j

/-- The two cuts specify the source phases as well as the reference phases. -/
theorem Realizes.source_eq (h : Realizes T B k p q) (i : Fin k.rows) :
    phaseCell (rootPhase (T.denominator (k.rowIndex i)) (T.frequency (k.rowIndex i))) =
      k.source p q i := by
  have hstep := (h.toMatches.admissible hs hf D T B).step i
  rw [h.cells] at hstep
  unfold source
  split_ifs at * <;> omega

/-- The selected denominator at every position is an ordinary endpoint vertex. -/
theorem Realizes.corner (h : Realizes T B k p q) (i : Fin k.rows) :
    T.denominator (k.rowIndex i) =
      parityCorner K (quadrantEvenNegative (k.cell p q i))
        (quadrantOddNegative (k.cell p q i)) := by
  rw [T.phase_corner hs hf D B (h.mem i), h.cells]

/-- Construct two cuts directly from one first-loss certificate. -/
theorem exists_realization (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) :
    ∃ k p q, Realizes T B k p q ∧ (p,q) ∈ k.candidates := by
  obtain ⟨k, hk⟩ := exists_matching T
  obtain ⟨p, q, hp, hr⟩ := (hk.admissible hs hf D T B).exists_cuts
  have H : Realizes T B k p q := ⟨hk, hp, hr⟩
  exact ⟨k, p, q, H, H.candidate hs hf D⟩

end PhaseChart

/-- Any failure of the original proposition supplies a genuine ordered word
in the five finite families, realized by a common weak numerator in a stable
failed box with the full nine-column moment identity. -/
theorem firstLoss_contactWord (hf : ¬ RobustSPRStatement) :
    ∃ (K : Box 8) (D : K.ContactCertificate)
      (T : FiniteContactWitness K (numeratorPoly D.weak))
      (B : ReferencePhase (numeratorPoly D.weak)) (k : PhaseChart) (p q : ℕ),
      K.Stable ∧ ¬ K.HasSPR ∧ PhaseChart.Realizes T B k p q ∧ (p,q) ∈ k.candidates := by
  obtain ⟨K, D, T, hs, hk, _⟩ := firstLoss_finite_contacts hf
  obtain ⟨B⟩ := exists_referencePhase hs hk D
  obtain ⟨k, p, q, h⟩ := PhaseChart.exists_realization hs hk D T B
  exact ⟨K, D, T, B, k, p, q, hs, hk, h⟩

end
end SPR.N8
