import SPR.General.Marginals.Spread
import SPR.General.Marginals.Variation
import SPR.General.Lift.Even

/-!
# Two full independent boxes with identical normalized marginal intervals

The existence of such boxes with opposite synthesis outcomes is equivalent
to failure of the unrestricted raw theorem. If the shared independent monic
envelope must also be stable, it is equivalent to failure of the monic theorem.
-/

namespace SPR.General

open WideBoxes

variable {n : ℕ}

namespace WideBoxes.RawBox

/-- Both inputs have all coefficients moving. The one with smaller leading
spread even excludes weak directions. The other solves the exact problem. -/
structure Opposite (A B : RawBox n) : Prop where
  stableA : A.Stable
  stableB : B.Stable
  fullA : ∀ i, A.lower i < A.upper i
  fullB : ∀ i, B.lower i < B.upper i
  same : A.envelope = B.envelope
  less : A.spread < B.spread
  tests : A.NegativeTests
  solved : B.Solved

theorem Opposite.failed {A B : RawBox n} (h : A.Opposite B) : ¬ A.Solved :=
  fun h₀ ↦ Witness.not_tests h.stableA h₀ h.tests

theorem Opposite.not_monic {A B : RawBox n} (h : A.Opposite B) : ¬ A.envelope.Solvable := by
  rintro ⟨b, hd, hb⟩
  exact h.failed ⟨b, hd, (A.ratio_iff_projective b).mpr fun p hp ↦ hb p (envelope_mem hp)⟩

/-- A failed full support supplies two full examples. Starting with a
fixed leader ensures that their joint monic envelope is stable. -/
private theorem examples {K : RawBox n} (hn : 3 ≤ n) (hs : K.Stable)
    (ht : K.NegativeTests) (hk : K.LowFull) :
    ∃ A B : RawBox n, A.Opposite B ∧
      (K.upper (Fin.last n) = K.lower (Fin.last n) → A.envelope.Stable) := by
  obtain ⟨t, hneg, r, hr, h, hsol⟩ := beyond hn hs ht hk
  let J := K.cut t
  have hj : J.Stable := cut_stable hs t
  obtain ⟨u, hu, _, h', ht'⟩ := small_change hj hneg hr h
  let A := J.tighten u h'
  let B := J.tighten r h
  have ha : A.Stable := stable_tighten hj h'
  have he : A.envelope = B.envelope := (envelope_tighten h').trans (envelope_tighten h).symm
  have hlt : A.spread < B.spread := by
    by_contra! hnot
    exact Witness.not_tests ha (solved_of_spread he.symm hnot hsol) ht'
  refine ⟨A, B, ⟨ha, stable_tighten hj h, tighten_full h' hu, tighten_full h hr,
    he, hlt, ht', hsol⟩, fun hf ↦ ?_⟩
  have hf' : J.upper (Fin.last n) = J.lower (Fin.last n) := by simp [J, cut, hf]
  rw [show A.envelope = J.envelope from envelope_tighten h', envelope_fixed hf']
  exact fun p hp ↦ J.stable_iff_projective.mp hj p ((J.projective_fixed hf' p).mpr hp)

end WideBoxes.RawBox

private theorem RawFailsAt.pair {S : Finset (Fin (n + 1))} (hf : RawFailsAt S)
    (hs : ∀ i, i ≠ Fin.last n → i ∈ S) :
    ∃ A B : RawBox n, A.Opposite B ∧ (Fin.last n ∉ S → A.envelope.Stable) := by
  have hn := hf.necessary.1
  obtain ⟨K, hk, hsupp, hno⟩ := hf
  obtain ⟨J, hj, hw, ht⟩ := RawBox.outer_negative (by omega) hk hno
  have he (i) := (hw i).trans (hsupp i)
  obtain ⟨A, B, hab, hstab⟩ := RawBox.examples hn hj ht
    (fun i hi ↦ (he i).mpr (hs i hi))
  refine ⟨A, B, hab, fun h ↦ hstab ?_⟩
  exact le_antisymm (le_of_not_gt (mt (he _).mp h)) (J.ordered _)

/-- The marginal ambiguity appears exactly in orders admitting a raw failure. -/
theorem opposite_iff : ¬ V n ↔ ∃ A B : RawBox n, A.Opposite B := by
  constructor
  · intro h
    unfold V at h
    push Not at h
    obtain ⟨K, hs, hf⟩ := h
    let S := Finset.univ.filter fun i ↦ K.lower i < K.upper i
    have ht : RawFailsAt S := ⟨K, hs, by simp [S], hf⟩
    obtain ⟨A, B, hab, _⟩ := (ht.mono (Finset.subset_univ S)).pair (by simp)
    exact ⟨A, B, hab⟩
  · rintro ⟨A, B, hab⟩ hv
    exact hab.failed (hv _ hab.stableA)

/-- Requiring the independent envelope to remain stable gives precisely
the orders admitting a monic counterexample. -/
theorem stable_opposite_iff :
    ¬ P n ↔ ∃ A B : RawBox n, A.Opposite B ∧ A.envelope.Stable := by
  constructor
  · intro h
    change ¬ ∀ K : Box n, K.Stable → K.Solvable at h
    push Not at h
    obtain ⟨K, hs, hf⟩ := h
    let S := Finset.univ.filter fun i ↦ K.lower i < K.upper i
    have ht : FailsAt S := ⟨K, hs, by simp [Box.Supports, S], hf⟩
    have hu := (failsAt_iff_fixed _).mp (ht.mono (Finset.subset_univ S))
    have hm (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
        i ∈ (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by
      induction i using Fin.lastCases with
      | last => exact (hi rfl).elim
      | cast j => simp
    obtain ⟨A, B, hab, hstab⟩ := hu.pair hm
    exact ⟨A, B, hab, hstab (last_not_in_support _)⟩
  · rintro ⟨A, B, hab, hs⟩ hp
    exact hab.not_monic (hp _ hs)

end SPR.General
