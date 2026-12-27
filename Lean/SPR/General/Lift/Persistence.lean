import SPR.General.Lift.Sequence
import SPR.General.Lift.Positions

/-!
# Every even-order failure gives a fixed-support monic tail

Choose one orientation, once for all subsequent orders. In that
orientation some stable box on the original support blocks one extra
high degree. The indefinitely extendible obstruction gives a monic
counterexample at every strictly larger order.
-/

namespace SPR.General

open WideBoxes

variable {n m : ℕ} {S : Finset (Fin (n + 1))}

namespace WideBoxes.RawBox

variable {K J : RawBox n}

theorem Inside.flip (h : K.Inside J) : K.flip.Inside J.flip :=
  ⟨fun i ↦ h.bounds i.rev, fun i ↦ h.room i.rev⟩

/-- In either orientation the wider raw box may be chosen before
attempting the high-degree test. Its stability is used for propagation. -/
theorem even_blocks (hn : Even n) (hs : K.Stable) (hf : ¬ K.Solved)
    (hi : K.Inside J) : J.Blocks (n + 1) ∨ J.flip.Blocks (n + 1) := by
  have hn' : 1 ≤ n := by
    by_contra! h
    have h0 : n = 0 := by omega
    subst n
    exact hf (K.constant_solution hs)
  by_contra! hnot
  obtain ⟨q, hq, hw⟩ := strict_high_inside hn' hs hf hi hnot.1
  obtain ⟨p, hp, hpw⟩ := low_of_flip (K := K)
    (strict_high_inside hn' (stable_flip hs)
      (fun hh ↦ hf ((solved_iff_flip hs).mpr hh)) hi.flip hnot.2)
  exact hf (solved_even_of_directions hs hn hp hq hpw hw)

end WideBoxes.RawBox

/-- One stable example on S which excludes the whole nonnegative
coefficient cone up to one degree above its order. -/
def HighFailure (S : Finset (Fin (n + 1))) : Prop :=
  ∃ K : RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧ K.Blocks (n + 1)

theorem HighFailure.raw (h : HighFailure S) : RawFailsAt S := by
  obtain ⟨K, hs, ht, hb⟩ := h
  exact ⟨_, hs, ht, hb.failed (Nat.le_succ _) hs⟩

/-- The two readings give an exact disjunction at even degree. -/
theorem even_iff_high (hn : Even n) :
    RawFailsAt S ↔ HighFailure S ∨ HighFailure (S.map Fin.revPerm.toEmbedding) := by
  constructor
  · rintro ⟨K, hs, ht, hf⟩
    obtain ⟨J, hj, hi, hu⟩ := RawBox.sparse_outer hs
    rcases RawBox.even_blocks hn hs hf hi with h | h
    · exact Or.inl ⟨J, hj, fun i ↦ (hu i).trans (ht i), h⟩
    · refine Or.inr ⟨J.flip, RawBox.stable_flip hj, fun i ↦ ?_, h⟩
      change J.lower i.rev < J.upper i.rev ↔ _
      rw [hu, ht, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨i.rev, hi, Fin.rev_rev _⟩, by
        rintro ⟨j, hj, rfl⟩
        simpa using hj⟩
  · rintro (h | h)
    · exact h.raw
    · have hf := h.raw.mirror
      have he : (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := by
        rw [Finset.map_map]
        have hid : (Fin.revPerm (n := n + 1)).toEmbedding.trans Fin.revPerm.toEmbedding =
            Function.Embedding.refl _ := by
          apply Function.Embedding.ext
          intro i
          exact Fin.rev_rev i
        rw [hid, Finset.map_refl]
      rwa [he] at hf

/-- Appending a single frozen coefficient preserves the stronger property. -/
theorem HighFailure.next (h : HighFailure S) : HighFailure (S.map Fin.castSuccEmb) := by
  obtain ⟨K, hs, ht, hb⟩ := h
  obtain ⟨δ, hd, _, hj, hk⟩ := hb.small_step hs zero_lt_one
  refine ⟨K.extend δ hd, hj, fun i ↦ ?_, hk⟩
  induction i using Fin.lastCases with
  | last => simp [RawBox.extend]
  | cast j => simp [RawBox.extend, ht]

/-- The old exponents are left in place, with no changes to their indices. -/
theorem HighFailure.persist (h : HighFailure S) (hm : n ≤ m) :
    HighFailure (S.map (Fin.castLEEmb (Nat.succ_le_succ hm))) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have he : Fin.castLEEmb (le_refl (n + 1)) = Function.Embedding.refl _ := by
      ext
      rfl
    rwa [he, Finset.map_refl]
  | succ m hm ih =>
    have h' := ih.next
    rw [Finset.map_map] at h'
    exact h'

/-- Normalize the new, fixed leading coefficient at each larger order. -/
theorem HighFailure.monic (h : HighFailure S) (hm : n + 1 ≤ m) :
    FailsAt (S.map (Fin.castLEEmb hm)) := by
  apply (failsAt_iff_fixed _).mpr
  rw [Finset.map_map]
  exact (h.persist (by omega : n ≤ m)).raw

/-- With counts alone, every even-order failure persists at all larger orders. -/
theorem FailureCount.tail {k : ℕ} (h : FailureCount n k) (hn : Even n) (hm : n < m) :
    ∃ T : Finset (Fin m), T.card = k ∧ FailsAt T := by
  obtain ⟨S, ht, hf⟩ := h
  rcases (even_iff_high hn).mp hf with ha | ha
  · exact ⟨_, by rw [Finset.card_map, ht], ha.monic hm⟩
  · exact ⟨_, by rw [Finset.card_map, Finset.card_map, ht], ha.monic hm⟩

end SPR.General
