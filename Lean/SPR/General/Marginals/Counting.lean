import SPR.General.Marginals.Threshold

/-!
# What the marginal intervals and the exact count determine

Failure at the same marginals as a successful box forces all lower
powers of the failed box to move. At count n the leader of the failed
box must be fixed. Equal supports force both inputs to have full width.
-/

namespace SPR.General.WideBoxes.RawBox

variable {n : ℕ} {K J : RawBox n}

noncomputable section

/-- All positions with nonzero physical width, including the leading position. -/
def active (K : RawBox n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i ↦ K.lower i < K.upper i

@[simp] theorem mem_active (K : RawBox n) (i : Fin (n + 1)) :
    i ∈ K.active ↔ K.lower i < K.upper i := by simp [active]

theorem active_full (h : ∀ i, K.lower i < K.upper i) : K.active = Finset.univ := by
  ext i
  simp [h]

theorem active_erase (j : Fin (n + 1)) (he : K.upper j = K.lower j)
    (hf : ∀ i, i ≠ j → K.lower i < K.upper i) : K.active = Finset.univ.erase j := by
  ext i
  rw [mem_active, Finset.mem_erase, and_iff_left (Finset.mem_univ _)]
  exact ⟨fun h hj ↦ by subst i; exact h.ne he.symm, hf i⟩

theorem erase_size (j : Fin (n + 1)) : (Finset.univ.erase j).card = n := by
  simp [Finset.card_erase_of_mem]

/-- Opposing outcomes do not require strict exclusion, positive width
or stability of the independently enlarged monic envelope. -/
structure Ambiguous (K J : RawBox n) : Prop where
  stableK : K.Stable
  stableJ : J.Stable
  equal : K.envelope = J.envelope
  failed : ¬ K.Solved
  solved : J.Solved

theorem Opposite.ambiguous (h : K.Opposite J) : K.Ambiguous J :=
  ⟨h.stableA, h.stableB, h.same, h.failed, h.solved⟩

theorem Ambiguous.less (h : K.Ambiguous J) : K.spread < J.spread :=
  lt_of_not_ge fun hle ↦ h.failed (solved_of_spread h.equal.symm hle h.solved)

theorem Ambiguous.all_lower (h : K.Ambiguous J) : K.LowFull := by
  intro i hi
  induction i using Fin.lastCases with
  | last => exact (hi rfl).elim
  | cast j =>
    by_contra! hle
    have hf : K.FrozenBelow := ⟨j, le_antisymm hle (K.ordered _)⟩
    exact h.less.not_ge (hf.maximal h.equal)

theorem Ambiguous.leader (h : K.Ambiguous J) : Fin.last n ∈ J.active :=
  (J.mem_active _).mpr ((one_lt_div (J.positive _)).mp
    (K.spread_one_le.trans_lt h.less))

theorem Ambiguous.not_raw (h : K.Ambiguous J) : ¬ V n :=
  fun hv ↦ h.failed (hv _ h.stableK)

theorem Ambiguous.fail_count (h : K.Ambiguous J) :
    (K.active = Finset.univ ∧ ¬ V n) ∨
      (K.active = Finset.univ.erase (Fin.last n) ∧ ¬ P n) := by
  by_cases ht : K.lower (Fin.last n) < K.upper (Fin.last n)
  · refine Or.inl ⟨active_full (fun i ↦ ?_), h.not_raw⟩
    by_cases hi : i = Fin.last n
    · rwa [hi]
    · exact h.all_lower i hi
  · have he := le_antisymm (le_of_not_gt ht) (K.ordered _)
    exact Or.inr ⟨active_erase _ he h.all_lower,
      fun hp ↦ h.failed (K.synthesis_of_fixed he h.stableK hp)⟩

theorem Ambiguous.same_support (h : K.Ambiguous J) (he : K.active = J.active) :
    K.active = Finset.univ := by
  rcases h.fail_count with a | b
  · exact a.1
  · have ht := h.leader
    rw [← he, b.1] at ht
    exact (Finset.notMem_erase _ _ ht).elim

end

end SPR.General.WideBoxes.RawBox
