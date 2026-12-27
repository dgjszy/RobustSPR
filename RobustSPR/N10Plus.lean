import SPR.General.Pole.Placement
import SPR.N11.Stability
import SPR.N11.Certificate
import SPR.N10.Sparse.Certificate
import SPR.N10.LowerMoment
import SPR.General.LowEndPropagation
import SPR.General.WeakStrictification
import SPR.General.RawSupports

/-!
# Monic counterexamples from ten on and sparse supports from eleven on
-/

namespace SPR.N11.Direct

open General

/-- An arbitrary amount of fixed padding may precede or follow the four moving
powers. The support is exactly the translate of the seed at 2, 5, 6 and 9. -/
theorem translated {n : ℕ} (p : ℕ) (hn : 11 + p ≤ n) :
    ∃ K : Box n, K.Stable ∧
      (∀ i, K.lower i < K.upper i ↔
        (i : ℕ) = p + 2 ∨ (i : ℕ) = p + 5 ∨ (i : ℕ) = p + 6 ∨ (i : ℕ) = p + 9) ∧
      ¬ ∃ b : Polynomial ℝ, b.natDegree = n ∧
        ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  let S : Set ℕ := {2, 5, 6, 9}
  have hb : ∀ i ∈ S, i < 11 := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hm : Pole.Moving N11.box S := by
    intro i
    simp only [N11.support, S, Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨K, hs, h, hf⟩ := Pole.translate N11.stable N11.both hb hm p hn
  refine ⟨K, hs, fun i ↦ ?_, hf⟩
  rw [h]
  simp [S]

/-- An explicit four-coordinate box with a stronger obstruction allowing a pole at zero. -/
theorem seed :
    N11.box.Stable ∧ N11.box.BlocksPole ∧
      N11.box.Supports (Pole.positions 11 {2, 5, 6, 9}) := by
  refine ⟨N11.stable, N11.blocks, fun i ↦ ?_⟩
  rw [N11.support, Pole.mem_positions]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Every order from eleven on admits a monic counterexample with exactly
four moving powers, at distances 2, 5, 6 and 9 below its leading power. -/
theorem fourPositions {n : ℕ} (hn : 11 ≤ n) :
    (Pole.positions n {2, 5, 6, 9}).card = 4 ∧
      FailsAt (Pole.positions n {2, 5, 6, 9}) := by
  have hmax : ∀ j ∈ ({2, 5, 6, 9} : Finset ℕ), j ≤ 11 := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h := Pole.tail seed.1 seed.2.1 hmax seed.2.2 hn
  exact ⟨h.1.trans (by decide), h.2⟩

/-- Exact widths for every count between four and the monic maximum.
Unlisted coordinates can all remain fixed. -/
theorem counterexample_of_count {n k : ℕ} (hn : 11 ≤ n) (hl : 4 ≤ k) (hu : k ≤ n) :
    ∃ S : Finset (Fin n), S.card = k ∧
      ∃ K : Box n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
        ¬ ∃ b : Polynomial ℝ, b.natDegree = n ∧
          ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w :=
  (fourPositions hn).2.count ((fourPositions hn).1.le.trans hl) hu

end SPR.N11.Direct

namespace SPR.N10.Sparse

open General

/-- An explicit counterexample with just five moving positions and a fixed leader. -/
theorem counterexample : box.Stable ∧ box.Supports moving ∧ ¬ box.Solvable :=
  ⟨stable, support, excludes⟩

/-- Every support containing 0, 1, 4, 5, 8 occurs in a failed monic decic box. -/
theorem counterexample_of_support {S : Finset (Fin 10)} (hs : moving ⊆ S) : FailsAt S :=
  (show FailsAt moving from ⟨box, counterexample⟩).mono hs

/-- All intermediate counts through ten occur independently. -/
theorem counterexample_of_count {k : ℕ} (hl : 5 ≤ k) (hu : k ≤ 10) :
    ∃ S : Finset (Fin 10), S.card = k ∧ FailsAt S :=
  (counterexample_of_support (Finset.Subset.refl moving)).count
    ((show moving.card = 5 by decide).le.trans hl) hu

end SPR.N10.Sparse

namespace SPR.N10.Direct

/-- B17a's explicit rational box has strict Hurwitz stability throughout
and excludes every nonzero numerator of degree at most ten on its twelve tests. -/
theorem counterexample :
    N10.box.FullWidthRational ∧ N10.box.Stable ∧
      ∀ b : Polynomial ℝ, b ≠ 0 → b.natDegree ≤ 10 →
        ∃ i : Fin 12, 0 < N10.frequency i ∧ N10.box.Contains (N10.denominator i) ∧
          General.ratioRe (N10.denominator i) b (N10.frequency i) < 0 := by
  refine ⟨N10.fullWidthRational, N10.stable, ?_⟩
  intro b hb hdegree
  obtain ⟨i, hi⟩ := N10.negative_test b hb hdegree
  exact ⟨i, N10.frequency_pos i, N10.denominator_mem i, hi⟩

/-- The original strictly positive real synthesis statement fails at order ten. -/
theorem not_P : ¬ General.P 10 :=
  General.not_P_of_excludesWeak (by decide) N10.stable N10.excludesWeak

end SPR.N10.Direct

namespace SPR.General.Direct

/-- For every order at least ten, a full-width rational ordinary monic box
has only strictly Hurwitz members. Every nonzero numerator of degree at most
the box order has a strictly negative ratio on a member at positive frequency. -/
theorem counterexample {n : ℕ} (hn : 10 ≤ n) :
    ∃ K : Box n, K.FullWidthRational ∧ K.Stable ∧
      ∀ b : Polynomial ℝ, b ≠ 0 → b.natDegree ≤ n →
        ∃ a : Polynomial ℝ, K.Contains a ∧
          ∃ w : ℝ, 0 < w ∧ ratioRe a b w < 0 := by
  rcases eq_or_lt_of_le hn with rfl | _
  · exact ⟨N10.box, N10.fullWidthRational, N10.stable, N10.excludesWeak⟩
  · exact rational_counterexample_of_failure
      (lower_failure_tail (by decide : 2 ≤ 10) hn N10.lower_seed)

/-- The original common exact-degree strict SPR proposition fails at every
order at least ten, with the full closed-box and all-finite-frequency quantifiers. -/
theorem not_P {n : ℕ} (hn : 10 ≤ n) : ¬ P n := by
  obtain ⟨K, _, hs, he⟩ := counterexample hn
  exact not_P_of_excludesWeak (by omega) hs he

end SPR.General.Direct
