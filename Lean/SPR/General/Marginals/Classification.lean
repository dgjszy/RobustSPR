import SPR.General.Marginals.Pinch

/-!
# Complete classification with identical marginals and equal counts

The two exceptional counts, n and n+1, correspond to monic failure and
raw failure respectively. Equal active positions leave only n+1.
-/

namespace SPR.General

open WideBoxes

variable {n : ℕ}

/-- Exactly one position is exchanged. The monic full input has no
nonzero weak numerator, and the input with moving leader succeeds. -/
theorem trade_iff :
    ¬ P n ↔ ∃ (A B : RawBox n) (i : Fin (n + 1)), i ≠ Fin.last n ∧ A.Ambiguous B ∧
      A.NegativeTests ∧ A.active = Finset.univ.erase (Fin.last n) ∧
      B.active = Finset.univ.erase i := by
  constructor
  · intro h
    obtain ⟨K, J, hpair, he⟩ := stable_opposite_iff.mp h
    have hf : RawFailsAt K.active :=
      ⟨K, hpair.stableA, fun i ↦ (K.mem_active i).symm, hpair.failed⟩
    have hn := hf.necessary.1
    obtain ⟨hs, ht, hr, hg⟩ := hpair.initial he
    exact RawBox.trade (by omega) hs ht (by simp [RawBox.independent]) hr hg
  · rintro ⟨A, B, _, _, h, _, ha, _⟩
    rcases h.fail_count with h' | h'
    · have hlast : Fin.last n ∈ A.active := h'.1.symm ▸ Finset.mem_univ _
      rw [ha] at hlast
      exact (Finset.notMem_erase _ _ hlast).elim
    · exact h'.2

/-- Exact count classification. The failure here may already be critical. -/
theorem marginal_count_iff (n k : ℕ) :
    (∃ A B : RawBox n, A.Ambiguous B ∧ A.active.card = k ∧ B.active.card = k) ↔
      (k = n ∧ ¬ P n) ∨ (k = n + 1 ∧ ¬ V n) := by
  constructor
  · rintro ⟨A, B, h, ha, _⟩
    rcases h.fail_count with h' | h'
    · exact Or.inr ⟨by rw [← ha, h'.1]; simp, h'.2⟩
    · exact Or.inl ⟨by rw [← ha, h'.1, RawBox.erase_size], h'.2⟩
  · rintro (⟨rfl, hp⟩ | ⟨rfl, hv⟩)
    · obtain ⟨A, B, i, _, h, _, ha, hb⟩ := trade_iff.mp hp
      exact ⟨A, B, h, by rw [ha, RawBox.erase_size], by rw [hb, RawBox.erase_size]⟩
    · obtain ⟨A, B, h⟩ := opposite_iff.mp hv
      exact ⟨A, B, h.ambiguous, by rw [RawBox.active_full h.fullA]; simp,
        by rw [RawBox.active_full h.fullB]; simp⟩

/-- Exact support classification, including the leading index in the support. -/
theorem marginal_support_iff (S : Finset (Fin (n + 1))) :
    (∃ A B : RawBox n, A.Ambiguous B ∧ A.active = S ∧ B.active = S) ↔
      S = Finset.univ ∧ ¬ V n := by
  constructor
  · rintro ⟨A, B, h, rfl, he⟩
    exact ⟨h.same_support he.symm, h.not_raw⟩
  · rintro ⟨rfl, hv⟩
    obtain ⟨A, B, h⟩ := opposite_iff.mp hv
    exact ⟨A, B, h.ambiguous, RawBox.active_full h.fullA, RawBox.active_full h.fullB⟩

end SPR.General
