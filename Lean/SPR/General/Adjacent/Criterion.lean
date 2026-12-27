import SPR.General.Adjacent.Cancellation
import SPR.General.Pole.Both

/-!
# Exact single-box criteria for an interior adjacent pair

One may allow both extra positions of a Laurent numerator, testing
only nonnegative pairing. A positive coefficient in either additional
position suffices. Even the entire weak cone is recovered when the two
extra coefficients are allowed to vanish.
-/

namespace SPR.General.Adjacent

open Polynomial WideBoxes

variable {n : ℕ} {K : RawBox n} {D : ℝ[X]}

theorem direction_of_pair (hs : K.Stable) {j : ℕ} (hl : 1 ≤ j) (hu : j + 1 < n)
    (hk : ∀ i, (i : Fin (n + 1)).val ≠ j → i.val ≠ j + 1 → K.lower i = K.upper i) :
    ∃ D, Direction K D := by
  obtain ⟨q, h₀, h₁, hd, hw⟩ := exists_direction hs hl hu hk
  exact ⟨q, h₀, h₁, hd, hw⟩

/-- A strict solution yields a positive top coefficient in the relaxed
problem. The other implication needs positivity at just one extra end. -/
theorem Direction.solved_iff (h : Direction K D) (hs : K.Stable) :
    K.Solved ↔ ∃ g : ℝ[X], Extended K g ∧ (0 < g.coeff 0 ∨ 0 < g.coeff (n + 2)) := by
  constructor
  · intro hk
    obtain ⟨b, _, hb, _, hw, _⟩ := RawBox.compatible_of_solved hs zero_lt_one hk
    have ht : 0 < (X * b).coeff (n + 2) := by
      rw [coeff_X_mul, ← hb.degree, coeff_natDegree]
      exact hb.top
    refine ⟨X * b, ⟨?_, by simp, ht.le, ?_⟩, Or.inr ht⟩
    · apply (natDegree_mul_le ..).trans
      rw [natDegree_X, hb.degree]
      omega
    · intro a ha w hp
      rw [Pole.pair_shift]
      exact (mul_pos hp ((Segment.frequencySPR_iff_pairing_pos (hs _ ha)).mp (hw a ha) w)).le
  · rintro ⟨g, hg, he⟩
    exact h.solve hs hg he

/-- Just two coefficient signs suffice for excluding all extended weak
numerators. The input may have arbitrary real endpoints. -/
theorem Direction.negative_iff (h : Direction K D) (hs : K.Stable) :
    K.NegativeTests ↔ ∀ g : ℝ[X], Extended K g → g = 0 := by
  constructor
  · exact fun ht _ hg ↦ h.excludes hs ht hg
  intro ht b hb hd
  by_contra! hn
  have hz : (X * b).natDegree ≤ n + 1 :=
    (natDegree_mul_le ..).trans (by rw [natDegree_X]; omega)
  have he : Extended K (X * b) := by
    refine ⟨hz.trans (Nat.le_succ _), by simp, ?_, ?_⟩
    · exact (coeff_eq_zero_of_natDegree_lt (hz.trans_lt (Nat.lt_succ_self _))).symm.le
    · intro a ha w hw
      rw [Pole.pair_shift]
      exact mul_nonneg hw.le (hn _ ha _)
  exact (mul_ne_zero X_ne_zero hb) (ht _ he)

/-- Neither extra power helps in the absence of a weak numerator. -/
theorem Direction.monic_block (h : Direction K D) (hs : K.Stable) (ht : K.NegativeTests)
    (he : K.upper (Fin.last n) = K.lower (Fin.last n)) :
    K.fixedScale.BlocksEnds := by
  intro g hg hd hnn
  by_contra! hw
  apply hg
  apply h.excludes hs ht
  refine ⟨hd, hnn 0, hnn _, fun a ha w _ ↦ ?_⟩
  obtain ⟨p, hp, r, hr, rfl⟩ := K.projective_of_contains ha
  have hh := hw p ((K.projective_fixed he p).mp hp) w
  have eq : Segment.pairing (X * (C r * p)) g w =
      r * Segment.pairing (X * p) g w := by
    simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
    ring
  rw [eq]
  exact mul_nonneg hr.le hh

end SPR.General.Adjacent
