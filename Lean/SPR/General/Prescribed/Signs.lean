import SPR.General.Prescribed.Escape

/-!
# Compact sets of prescribed factors of either sign

Normalize the sign by adjoining the negatives and retaining the
closed positive half of the top coefficient. The zero boundary is
never reached because all factors have the same actual degree.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes Set

noncomputable section

variable {n q : ℕ} {K : RawBox n} {D : Set (RowSpace q)} {g : ℝ[X]}

def Factors (D : Set (RowSpace q)) : Prop :=
  ∀ u ∈ D, (numeratorPoly u).natDegree = q ∧ IsHurwitz (numeratorPoly u)

def positivePart (D : Set (RowSpace q)) :=
  (D ∪ (fun u ↦ -u) '' D) ∩ {u | 0 ≤ u (Fin.last q)}

theorem compact_part (hc : IsCompact D) : IsCompact (positivePart D) :=
  (hc.union (hc.image continuous_neg)).inter_right
    (isClosed_le continuous_const (continuous_apply _))

theorem neg_poly (u : RowSpace q) : numeratorPoly (-u) = -numeratorPoly u := by
  simp [numeratorPoly, polynomial, Finset.sum_neg_distrib]

theorem Factors.part (hf : Factors D) : Factors (positivePart D) := by
  rintro u ⟨hu, _⟩
  rcases hu with hu | ⟨v, hv, rfl⟩
  · exact hf _ hu
  · rw [neg_poly]
    simpa [IsHurwitz, IsRoot] using hf _ hv

theorem Factors.valid (hf : Factors D) : Valid (positivePart D) := by
  intro u hu
  obtain ⟨he, hg⟩ := hf.part _ hu
  refine ⟨hg, lt_of_le_of_ne ?_ (leadingCoeff_ne_zero.mpr (FixedFactor.nz hg)).symm⟩
  rw [leadingCoeff, he]
  exact (show 0 ≤ u (Fin.last q) from hu.2).trans_eq (coeff_numeratorPoly u (Fin.last q)).symm

theorem exclude_part
    (h : ∀ u ∈ positivePart D, ¬ FixedFactor.Solved K (numeratorPoly u)) :
    ∀ u ∈ D, ¬ FixedFactor.Solved K (numeratorPoly u) := by
  intro u hu hu'
  rcases le_total 0 (u (Fin.last q)) with hp | hn
  · exact h _ ⟨Or.inl hu, hp⟩ hu'
  · have hm : -u ∈ positivePart D :=
      ⟨Or.inr ⟨u, hu, rfl⟩, neg_nonneg.mpr hn⟩
    apply h _ hm
    obtain ⟨f, he, hw⟩ := hu'
    rw [neg_poly]
    refine ⟨-f, by rw [natDegree_neg, natDegree_neg, he], fun a ha w ↦ ?_⟩
    simpa only [neg_mul, ratioRe, eval₂_neg, neg_div_neg_eq] using hw a ha w

end

end SPR.General.Prescribed
