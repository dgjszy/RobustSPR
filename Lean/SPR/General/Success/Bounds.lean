import SPR.General.Success.Parity

/-!
# Necessary positions and orders

The coefficient at power zero in a constant numerator must be nonzero
even when its natural degree is zero. Here we choose it equal to one.
All other degrees through two use the existing explicit solutions.
-/

namespace SPR.General

open Polynomial WideBoxes

variable {n : ℕ}

/-- The constant case needs no frequency estimate. -/
theorem WideBoxes.RawBox.constant_solution (K : RawBox 0) (hs : K.Stable) :
    ∃ b : ℝ[X], b.natDegree = 0 ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  refine ⟨1, natDegree_one, fun a ha ↦ ?_⟩
  apply (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mpr
  intro w
  rw [pairing_sum ha.1.le natDegree_one.le]
  norm_num [pairingCoeff_sum, coeff_one]
  exact K.coeff_pos ha 0

/-- A necessary lower bound for the order and for the number of independent widths. -/
theorem RawFailsAt.necessary {S : Finset (Fin (n + 1))} (h : RawFailsAt S) :
    3 ≤ n ∧ 2 ≤ S.card ∧
      (∃ i ∈ S, (i : ℕ) % 2 = 0) ∧ (∃ j ∈ S, (j : ℕ) % 2 = 1) := by
  obtain ⟨K, hs, ht, hf⟩ := h
  have hn : 3 ≤ n := by
    by_contra! hn
    rcases n with _ | n
    · exact hf (K.constant_solution hs)
    · exact hf (synthesize_low_orders (by omega) (by omega) K hs)
  obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩⟩ := RawBox.both_parities (by omega) hs hf
  have hiS := (ht i).mp hi'
  have hjS := (ht j).mp hj'
  refine ⟨hn, ?_, ⟨i, hiS, hi⟩, ⟨j, hjS, hj⟩⟩
  have hne : i ≠ j := by rintro rfl; omega
  have hb : ({i, j} : Finset (Fin (n + 1))) ⊆ S := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hiS
    · exact (Finset.mem_singleton.mp ht).symm ▸ hjS
  simpa [hne] using Finset.card_le_card hb

end SPR.General
