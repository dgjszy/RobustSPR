import SPR.General.Lift.Even
import SPR.General.Success.Bounds

/-!
# Thresholds at a fixed order

The counts admitting at least one failed box form a final interval
which may be empty. When a monic theorem is available at that order,
every failed box has to move both endpoints of its coefficient list.
-/

namespace SPR.General

open Polynomial WideBoxes

variable {n : ℕ}

/-- Failure is existential in the support and in the independent box. -/
def FailureCount (n k : ℕ) : Prop :=
  ∃ S : Finset (Fin (n + 1)), S.card = k ∧ RawFailsAt S

/-- The stricter version in which the leader itself must vary. -/
def LeaderFailureCount (n k : ℕ) : Prop :=
  ∃ S : Finset (Fin (n + 1)), S.card = k ∧ Fin.last n ∈ S ∧ RawFailsAt S

/-- Reflect all the active powers at once. No new width is introduced. -/
theorem RawFailsAt.mirror {S : Finset (Fin (n + 1))} (h : RawFailsAt S) :
    RawFailsAt (S.map (Fin.revPerm.toEmbedding)) := by
  obtain ⟨K, hs, ht, hf⟩ := h
  refine ⟨K.flip, RawBox.stable_flip hs, ?_, fun h ↦ hf ((RawBox.solved_iff_flip hs).mpr h)⟩
  intro i
  change K.lower i.rev < K.upper i.rev ↔ _
  rw [ht, Finset.mem_map]
  exact ⟨fun hi ↦ ⟨i.rev, hi, Fin.rev_rev _⟩, by
    rintro ⟨j, hj, rfl⟩
    simpa using hj⟩

/-- A failed family with moving constant yields one with moving leader
at each admissible count, starting at the original count. -/
theorem RawFailsAt.from_constant {S : Finset (Fin (n + 1))} (h : RawFailsAt S)
    (h0 : 0 ∈ S) {k : ℕ} (hl : S.card ≤ k) (hu : k ≤ n + 1) :
    LeaderFailureCount n k := by
  obtain ⟨T, ht, _, he⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ S) hl (by simpa using hu)
  refine ⟨_, ?_, ?_, (h.mono ht).mirror⟩
  · rwa [Finset.card_map]
  · exact Finset.mem_map.mpr ⟨0, ht h0, Fin.rev_zero n⟩

/-- Making the leading interval mandatory costs at most one extra
coordinate. This applies also when k=n+1. -/
theorem FailureCount.leading {k : ℕ} (h : FailureCount n k) :
    LeaderFailureCount n k ∨ LeaderFailureCount n (k+1) := by
  obtain ⟨S, rfl, hf⟩ := h
  by_cases ht : Fin.last n ∈ S
  · exact .inl ⟨S, rfl, ht, hf⟩
  · exact .inr ⟨_, Finset.card_insert_of_notMem ht, Finset.mem_insert_self ..,
      hf.mono (Finset.subset_insert ..)⟩

/-- At an order with a monic synthesis theorem, neither end may be frozen. -/
theorem RawFailsAt.ends {S : Finset (Fin (n + 1))} (h : RawFailsAt S) (hp : P n) :
    0 ∈ S ∧ Fin.last n ∈ S := by
  obtain ⟨K, hs, ht, hf⟩ := h
  constructor
  · apply (ht _).mp
    by_contra h
    have he : K.flip.upper (Fin.last n) = K.flip.lower (Fin.last n) := by
      simpa [RawBox.flip] using le_antisymm (le_of_not_gt h) (K.ordered 0)
    exact hf ((RawBox.solved_iff_flip hs).mpr
      (K.flip.synthesis_of_fixed he (RawBox.stable_flip hs) hp))
  · apply (ht _).mp
    by_contra h
    have he := le_antisymm (le_of_not_gt h) (K.ordered (Fin.last n))
    exact hf (K.synthesis_of_fixed he hs hp)

/-- Every attainable count forces all larger admissible counts, even if
the original support had a free leading power. -/
theorem FailureCount.upward {k l : ℕ} (h : FailureCount n k) (hl : k ≤ l)
    (hu : l ≤ n + 1) : FailureCount n l := by
  obtain ⟨S, hs, hf⟩ := h
  exact hf.count (hs.le.trans hl) hu

/-- With n+2 used for an empty set, every order has one threshold.
The lower bound two uses the fixed-parity theorem, including order zero. -/
theorem count_threshold (n : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ n + 2 ∧
      ∀ k : ℕ, FailureCount n k ↔ m ≤ k ∧ k ≤ n + 1 := by
  classical
  by_cases h : ∃ k, FailureCount n k
  · let m := Nat.find h
    have hm : FailureCount n m := Nat.find_spec h
    have upper {k : ℕ} (hk : FailureCount n k) : k ≤ n + 1 := by
      obtain ⟨S, rfl, _⟩ := hk
      simpa using S.card_le_univ
    have low : 2 ≤ m := by
      obtain ⟨S, hs, hf⟩ := hm
      exact hf.necessary.2.1.trans_eq hs
    exact ⟨m, low, (upper hm).trans (Nat.le_succ _), fun k ↦
      ⟨fun hk ↦ ⟨Nat.find_min' h hk, upper hk⟩, fun hk ↦ hm.upward hk.1 hk.2⟩⟩
  · refine ⟨n+2, by omega, le_rfl, fun k ↦ ⟨fun hk ↦ (h ⟨k, hk⟩).elim, fun hk ↦ ?_⟩⟩
    omega

end SPR.General
