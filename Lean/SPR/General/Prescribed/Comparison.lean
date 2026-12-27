import SPR.General.Prescribed.Reverse
import SPR.General.Prescribed.Signs
import SPR.General.Prescribed.Shape
import SPR.General.Regular.Ends

/-!
# A single change of frequency units defeats a compact choice of factors

A blocked end reduces the compact family, after a dilation, to the
constant term of each factor. In the other orientation, reverse both
the factor and the box first. The two changes of scale are rational.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes Set

noncomputable section

variable {n q : ℕ} {K : RawBox n} {D : Set (RowSpace q)}
  {S : Finset (Fin (n + 1))}

/-- Even allowing a different numerator for each g, no g in D works. -/
def Excludes (K : RawBox n) (D : Set (RowSpace q)) : Prop :=
  ∀ u ∈ D, ¬ FixedFactor.Solved K (numeratorPoly u)

/-- The endpoints are transformed only by a common frequency change
and an overall gain. -/
theorem rescale (hs : K.Stable) (hb : K.Blocks (n + 1) ∨ K.flip.Blocks (n + 1))
    (hc : IsCompact D) (hf : Factors D) :
    ∃ J, Rescaled K J ∧ J.Stable ∧ Excludes J D := by
  have hd := compact_part hc
  have hv := hf.valid
  rcases hb with h | h
  · obtain ⟨ε, hε, hh⟩ := escape hs h hd hv
    obtain ⟨r, hr, ht⟩ := exists_rat_btwn hε
    exact ⟨stretch K hr, forward K hr, stable hs hr, exclude_part (hh _ hr ht)⟩
  · have hs' := RawBox.stable_flip hs
    obtain ⟨ε, hε, hh⟩ := escape hs' h (rev_compact hd)
      (rev_valid hv (fun u hu ↦ (hf.part u hu).1))
    obtain ⟨r, hr, ht⟩ := exists_rat_btwn hε
    refine ⟨_, backward K hr, RawBox.stable_flip (stable hs' hr), exclude_part ?_⟩
    intro u hu HG
    have hnone := hh _ hr ht (rev u) ⟨u, hu, rfl⟩
    rw [rev_poly] at hnone
    exact hnone (reverse (stable hs' hr) (hf.part u hu).1 (hv u hu).1 (hv u hu).2 HG)

theorem negative (hs : K.Stable) (hb : K.Blocks (n + 1)) : K.NegativeTests := by
  intro f hn hd
  by_contra! h
  obtain ⟨a, ha, w, hw⟩ := hb _ hn (hd.trans (Nat.le_succ _)) (Witness.weak_coefficients hs hd h)
  exact hw.not_ge (h a ha w)

theorem negative_flip (hs : K.Stable) (ht : K.NegativeTests) (hn : 3 ≤ n) :
    K.flip.NegativeTests := by
  intro f hf hd
  by_contra! h
  have hw : Regular.Weak K.flip f :=
    ⟨hn, RawBox.stable_flip hs,
      fun h ↦ Witness.not_tests hs ((RawBox.solved_iff_flip hs).mpr h) ht, hf, hd, h⟩
  have H := hw.flip
  rw [RawBox.flip_flip] at H
  obtain ⟨a, ha, w, hw⟩ := ht _ H.ne H.degree
  exact hw.not_ge (H.pair a ha w)

/-- At least one of the two orientations admits a box excluding
every nonzero nonnegative-coefficient candidate up to degree n+1. -/
def EitherEnd (S : Finset (Fin (n + 1))) : Prop :=
  HighFailure S ∨ HighFailure (S.map Fin.revPerm.toEmbedding)

theorem blocked (h : EitherEnd S) :
    ∃ K : RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      K.NegativeTests ∧ (K.Blocks (n + 1) ∨ K.flip.Blocks (n + 1)) := by
  rcases h with ⟨K, hs, ht, hb⟩ | h'
  · exact ⟨K, hs, ht, negative hs hb, Or.inl hb⟩
  · have hn := h'.raw.necessary.1
    obtain ⟨K, hs, ht, hb⟩ := h'
    refine ⟨K.flip, RawBox.stable_flip hs, fun i ↦ ?_, negative_flip hs (negative hs hb) hn,
      Or.inr (by rwa [RawBox.flip_flip])⟩
    change K.lower i.rev < K.upper i.rev ↔ _
    rw [ht, Finset.mem_map]
    constructor
    · rintro ⟨j, hj, he⟩
      change j.rev = i.rev at he
      rwa [← Fin.rev_injective he]
    · exact fun hi ↦ ⟨i, hi, rfl⟩

/-- Each compact collection can be excluded by a single example on S. -/
theorem exclude (h : EitherEnd S) (hc : IsCompact D) (hf : Factors D) :
    ∃ K : RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      K.NegativeTests ∧ Excludes K D := by
  obtain ⟨K, hs, ht, hn, hb⟩ := blocked h
  obtain ⟨J, hr, hj, hu⟩ := rescale hs hb hc hf
  exact ⟨J, hj, fun i ↦ (hr.support i).trans (ht i), hr.negative hn, hu⟩

end

end SPR.General.Prescribed
