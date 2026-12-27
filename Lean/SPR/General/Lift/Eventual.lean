import SPR.General.Lift.Persistence

/-!
# The eventual threshold for sparse failures

An exact count occurring once at an even order occurs at every higher
order, even with a fixed monic leader. This yields a common eventual
threshold for the two synthesis problems on the even orders, and an
upper bound on the odd orders. Isolated odd-order failures below the
threshold are not ruled out.
-/

namespace SPR.General

variable {n k m : ℕ}

/-- A monic failure with exactly k independently moving lower powers. -/
def MonicCount (n k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ FailsAt S

/-- Realization at some even order, without prescribing which order. -/
def EvenCount (k : ℕ) : Prop := ∃ n : ℕ, Even n ∧ FailureCount n k

theorem MonicCount.raw (h : MonicCount n k) : FailureCount n k := by
  obtain ⟨S, ht, hf⟩ := h
  exact ⟨_, (Finset.card_map _).trans ht, (failsAt_iff_fixed S).mp hf⟩

theorem MonicCount.upward {l : ℕ} (h : MonicCount n k) (hl : k ≤ l)
    (hu : l ≤ n) : MonicCount n l := by
  obtain ⟨S, ht, hf⟩ := h
  exact hf.count (ht.le.trans hl) hu

theorem EvenCount.monic (h : EvenCount k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → MonicCount n k := by
  obtain ⟨d, hd, hf⟩ := h
  exact ⟨d + 1, fun _ hn ↦ hf.tail hd hn⟩

theorem occurrence_even_of_tail (h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → FailureCount n k) :
    EvenCount k := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N + N, ⟨N, rfl⟩, hN _ (by omega)⟩

theorem even_tail_iff (k : ℕ) :
    (EvenCount k ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → MonicCount n k) ∧
    (EvenCount k ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → FailureCount n k) := by
  have hmono : (∃ N : ℕ, ∀ n : ℕ, N ≤ n → MonicCount n k) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → FailureCount n k := by
    rintro ⟨N, hN⟩
    exact ⟨N, fun _ hn ↦ (hN _ hn).raw⟩
  exact ⟨⟨EvenCount.monic, occurrence_even_of_tail ∘ hmono⟩,
    ⟨hmono ∘ EvenCount.monic, occurrence_even_of_tail⟩⟩

/-- The same number works in both eventual statements. The lower bound
on individual counts is unconditional only on the even orders. -/
theorem eventual_threshold (h₄ : EvenCount 4) :
    ∃ ν N : ℕ, 2 ≤ ν ∧ ν ≤ 4 ∧
      (∀ k : ℕ, EvenCount k ↔ ν ≤ k) ∧
      ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
        (ν ≤ k → k ≤ n → MonicCount n k) ∧
        (ν ≤ k → k ≤ n + 1 → FailureCount n k) ∧
        (Even n → FailureCount n k → ν ≤ k) := by
  classical
  have hex : ∃ k, EvenCount k := ⟨4, h₄⟩
  let ν := Nat.find hex
  have hν : EvenCount ν := Nat.find_spec hex
  have hlow : 2 ≤ ν := by
    obtain ⟨_, _, S, ht, hf⟩ := hν
    exact hf.necessary.2.1.trans_eq ht
  obtain ⟨N, hN⟩ := hν.monic
  refine ⟨ν, N, hlow, Nat.find_min' hex h₄, fun k ↦ ⟨Nat.find_min' hex, ?_⟩, ?_⟩
  · intro h
    apply (even_tail_iff k).1.mpr
    exact ⟨max N k, fun n hn ↦ (hN n (le_of_max_le_left hn)).upward h
      (le_of_max_le_right hn)⟩
  · intro n hn k
    exact ⟨(hN n hn).upward, (hN n hn).raw.upward,
      fun he hf ↦ Nat.find_min' hex ⟨n, he, hf⟩⟩

end SPR.General
