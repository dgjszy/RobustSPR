import SPR.General.Lift.Block

/-!
# A weak high-degree direction obtained from the next monic order

If every sufficiently small leading extension is solvable, take a
nonzero limit in the compact coefficient simplex. Here compactness
is used contrapositively. An open violating row for every normalized
candidate at ε=0 would contradict strict solvability for small ε>0.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

variable {n : ℕ} (K : RawBox n)

/-- All the old coefficients are independent in the higher-order monic box.
Only the new leader is fixed. No limit numerator is assumed to be strict. -/
theorem high_weak_of_extension (hs : K.Stable)
    (hp : ∀ δ, ∀ hd : 0 < δ, (K.extend δ hd).Stable → (K.extend δ hd).Solved) :
    ∃ b : ℝ[X], b ≠ 0 ∧ b.natDegree ≤ n + 1 ∧ (∀ j, 0 ≤ b.coeff j) ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a b w := by
  by_contra! h
  have hk : K.Blocks (n + 1) := h
  obtain ⟨r, hr, hcut⟩ := hk.extend hs
  obtain ⟨hstab, hb⟩ := hcut (r / 2) (half_pos hr) (half_lt_self hr)
  exact hb.failed le_rfl hstab (hp _ _ hstab)

/-- The unrestricted monic theorem gives the extension hypothesis. -/
theorem high_weak (hs : K.Stable) (hp : P (n + 1)) :
    ∃ b : ℝ[X], b ≠ 0 ∧ b.natDegree ≤ n + 1 ∧ (∀ j, 0 ≤ b.coeff j) ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a b w :=
  K.high_weak_of_extension hs fun δ hd hstab ↦
    (K.extend δ hd).synthesis_of_fixed (by simp [extend]) hstab hp

/-- The positions of the lower n+1 coefficients are unchanged during
the extension. Hence it suffices to rule out failure on this support. -/
theorem high_weak_at (hs : K.Stable) {S : Finset (Fin (n + 1))}
    (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S) (hp : ¬ FailsAt S) :
    ∃ b : ℝ[X], b ≠ 0 ∧ b.natDegree ≤ n + 1 ∧ (∀ j, 0 ≤ b.coeff j) ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ Segment.pairing a b w := by
  apply K.high_weak_of_extension hs
  intro δ hd hstab
  by_contra hf
  apply hp
  apply (failsAt_iff_fixed S).mpr
  refine ⟨_, hstab, ?_, hf⟩
  intro i
  induction i using Fin.lastCases with
  | last => simp [extend]
  | cast j => simp [extend, ht]

end SPR.General.WideBoxes.RawBox
