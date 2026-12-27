import RobustSPR.General
import RobustSPR.N4
import RobustSPR.N5
import RobustSPR.N7
import RobustSPR.N8
import RobustSPR.N10Plus
import RobustSPR.VariableLeading.Nonic
import SPR.N6.Two.Threshold
import SPR.N7.Raw.Exclusion

/-!
# Variable-leading classification and exact support counts
-/

namespace SPR.General.Direct

/-- Unconditional variable-leader results from the direct small-order
constructions and the existing monic quintic and septic proofs. -/
theorem rawSmallOrders {n : ℕ} (hn : n ≤ 4 ∨ n = 6) : V n := by
  rcases hn with hn | rfl
  · rcases lt_or_eq_of_le hn with ht | rfl
    · exact N3.through_three (by omega)
    · exact raw_even_of_monic_succ (by decide)
        (N5.Direct.general_of_quintic N5.Direct.robustSPR)
  · exact raw_even_of_monic_succ (by decide) N7.robustSPR

end SPR.General.Direct

namespace SPR.General.Direct

/-- Positive-width leading intervals, with the count including the leader.
At ten the reflection of the constant interval saves one position. -/
theorem withMovingLeader {n k : ℕ} (hu : k ≤ n + 1)
    (hl : (n = 9 ∧ 6 ≤ k) ∨ (10 ≤ n ∧ 5 ≤ k)) :
    ∃ T : Finset (Fin (n + 1)), T.card = k ∧ Fin.last n ∈ T ∧ RawFailsAt T := by
  rcases hl with ⟨rfl, h⟩ | ⟨hn, h⟩
  · exact N9.FreeLeading.counterexample_of_count h hu
  rcases eq_or_lt_of_le hn with rfl | hn
  · have hf : FailsAt N10.Sparse.moving := ⟨_, N10.Sparse.counterexample⟩
    apply ((failsAt_iff_fixed _).mp hf).from_constant (by decide) _ hu
    rwa [Finset.card_map, show N10.Sparse.moving.card = 5 by decide]
  · have hf := N11.Direct.fourPositions hn
    exact hf.2.count_with_leader (hf.1.trans_lt h) hu

/-- Existence at each exact count, allowing the leading interval to be fixed.
These are upper bounds on the least possible count in each order. -/
theorem failureCounts {n k : ℕ} (hu : k ≤ n + 1)
    (hl : (n = 9 ∧ 6 ≤ k) ∨ (n = 10 ∧ 5 ≤ k) ∨ (11 ≤ n ∧ 4 ≤ k)) :
    ∃ S : Finset (Fin (n + 1)), S.card = k ∧ RawFailsAt S := by
  rcases hl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hn, h⟩
  · obtain ⟨T, ht, _, hf⟩ := N9.FreeLeading.counterexample_of_count h hu
    exact ⟨T, ht, hf⟩
  · have hf : FailsAt N10.Sparse.moving := ⟨_, N10.Sparse.counterexample⟩
    apply ((failsAt_iff_fixed _).mp hf).count _ hu
    rw [Finset.card_map, show N10.Sparse.moving.card = 5 by decide]
    exact h
  · have hf := N11.Direct.fourPositions hn
    apply ((failsAt_iff_fixed _).mp hf.2).count _ hu
    rwa [Finset.card_map, hf.1]

/-- A common eventual threshold lies in {2,3,4}. At every sufficiently
large even order it is the exact threshold for both versions, and at
each sufficiently large odd order it is an upper bound. -/
theorem eventualThreshold :
    ∃ ν N : ℕ, 2 ≤ ν ∧ ν ≤ 4 ∧
      (∀ k : ℕ, EvenCount k ↔ ν ≤ k) ∧
      ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
        (ν ≤ k → k ≤ n → MonicCount n k) ∧
        (ν ≤ k → k ≤ n + 1 → FailureCount n k) ∧
        (Even n → FailureCount n k → ν ≤ k) :=
  eventual_threshold ⟨12, by decide, failureCounts (by decide) (by omega)⟩

/-- The proposed sufficient condition holds. Its converse already fails at
order nine, and four independent intervals suffice from order eleven on. -/
theorem tenNotNecessary :
    (∀ n k : ℕ, k ≤ n + 1 → 10 ≤ k → FailureCount n k) ∧
      FailureCount 9 6 ∧ FailureCount 10 5 ∧ (∀ n : ℕ, 11 ≤ n → FailureCount n 4) :=
  ⟨fun n k hu _ ↦ failureCounts hu (by omega),
    failureCounts (by decide) (by omega), failureCounts (by decide) (by omega),
    fun n _ ↦ failureCounts (by omega) (by omega)⟩

end SPR.General.Direct

namespace SPR.General.Direct

/-- Already in degree nine and in every higher degree, even full support
and all normalized marginal intervals together do not decide synthesis. -/
theorem marginalExamples {n : ℕ} (hn : 9 ≤ n) :
    ∃ A B : WideBoxes.RawBox n, A.Opposite B := by
  obtain ⟨_, _, K, hs, _, hf⟩ := failureCounts (n := n) (k := n + 1) le_rfl (by omega)
  exact (sameMarginals n).mp (fun hv ↦ hf (hv K hs))

/-- The same ambiguity can occur inside a stable independent monic
envelope at every order from ten onward. -/
theorem stableMarginalExamples {n : ℕ} (hn : 10 ≤ n) :
    ∃ A B : WideBoxes.RawBox n, A.Opposite B ∧ A.envelope.Stable :=
  (stableMarginals n).mp (not_P hn)

end SPR.General.Direct

namespace SPR.N7

/-- Septic synthesis for a positive, possibly variable leading coefficient.
Every other interval may independently be degenerate. -/
theorem variableLeading : General.V 7 :=
  Raw.synthesis N8.robustSPR

end SPR.N7

namespace SPR.General.Direct

/-- The entire closed range through degree seven for independent boxes,
including the leading coordinate. -/
theorem rawThroughSeven {n : ℕ} (hn : n ≤ 7) : V n := by
  by_cases h : n = 7
  · exact h ▸ N7.variableLeading
  by_cases h' : n = 5
  · exact h' ▸ N5.Direct.variableLeading
  exact rawSmallOrders (by omega)

open Polynomial WideBoxes

/-- At every positive order through four there is a common numerator one
degree below the denominator. One small leading term suffices to restore
the original degree. -/
theorem properThroughFour {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 4)
    (K : RawBox n) (hs : K.Stable) :
    ∃ b : ℝ[X], b.natDegree + 1 = n ∧
      (∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
        (b + C e * X^n).natDegree = n ∧
        ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (b + C e * X^n) w := by
  obtain ⟨b,hd,hb⟩ := N4.Proper.through_four hn hu K hs
  exact ⟨b,hd,hb,RawBox.pad_leading hs (by omega) hb⟩

/-- Exact threshold for an auxiliary question. NoProper forbids strict
relative degree one. NeedsDegree also requires original solvability and
excludes every nonzero weak lower degree. The witnesses may differ. -/
theorem degreeThreshold {n k : ℕ} (hn : 1 ≤ n) :
    (Constant.Occurs n k Constant.NoProper ↔
      k ≤ n + 1 ∧ (n = 5 ∧ 3 ≤ k ∨ 6 ≤ n ∧ 2 ≤ k)) ∧
    (Constant.Occurs n k Constant.NeedsDegree ↔
      k ≤ n + 1 ∧ (n = 5 ∧ 3 ≤ k ∨ 6 ≤ n ∧ 2 ≤ k)) := by
  have h := N6.Two.sufficient (n := n) (k := k) N5.Direct.variableLeading
    (rawThroughSeven (by decide : 6 ≤ 7) _ N6.Two.stable)
  exact ⟨⟨N6.Two.necessary hn,fun hu ↦ (h hu).weaken⟩,
    ⟨fun he ↦ N6.Two.necessary hn he.weaken,h⟩⟩

/-- From six on, powers one and four suffice for excluding the weak
zero-constant face. Every specified superset is realizable. -/
theorem forcedConstant {n : ℕ} (hn : 6 ≤ n) (S : Finset (Fin (n + 1)))
    (hm : ∀ i : Fin (n + 1), i.val = 1 ∨ i.val = 4 → i ∈ S) :
    ∃ J : RawBox n, J.Stable ∧ J.Solved ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ n → b.coeff 0 = 0 →
        ∃ a, J.Contains a ∧ ∃ w : ℝ, w ≠ 0 ∧ ratioRe a b w < 0 :=
  N6.Two.origin (rawThroughSeven (by decide : 6 ≤ 7) _ N6.Two.stable) hn S hm

/-- The reversed locations force actual degree n even for every nonzero
weak numerator of degree at most n. A strict degree-n solution exists. -/
theorem forcedDegree {n : ℕ} (hn : 6 ≤ n) (S : Finset (Fin (n + 1)))
    (hm : ∀ i : Fin (n + 1), i.val = n - 1 ∨ i.val = n - 4 → i ∈ S) :
    ∃ J : RawBox n, J.Stable ∧ J.Solved ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      ∀ b : ℝ[X], b ≠ 0 → b.natDegree < n →
        ∃ a, J.Contains a ∧ ∃ w : ℝ, w ≠ 0 ∧ ratioRe a b w < 0 :=
  N6.Two.proper (rawThroughSeven (by decide : 6 ≤ 7) _ N6.Two.stable) hn S hm

/-- The same two powers move in every prefix. Normalize any nonzero
weak numerator by its constant. All coefficients above degree seven
can then be forced below arbitrary prescribed positive caps. -/
theorem coefficientSeries :
    ∃ R : ℝ, 0 < R ∧ ∀ u v : ℕ → ℝ, (∀ j, 0 < u j) → (∀ j, 0 < v j) →
      ∃ J : ∀ m : ℕ, RawBox (6 + m), J 0 = N6.Two.box ∧
       (∀ m, (J m).Stable ∧ (J m).Solved ∧
        (∀ i, (J m).lower i < (J m).upper i ↔ i.val = 1 ∨ i.val = 4) ∧
        ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ 6 + m →
          (∀ a, (J m).Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) →
          0 < b.coeff 0 ∧ ∀ i, b.coeff i < (if i ≤ 7 then R else u i) * b.coeff 0) ∧
       ∀ m, ∃ δ : ℝ, ∃ hd : 0 < δ, δ < v m ∧ J (m + 1) = (J m).extend δ hd :=
  N6.Two.series (rawThroughSeven (by decide : 6 ≤ 7) _ N6.Two.stable)

/-- At every order from nine on some positive-leading stable box fails. -/
theorem not_V {n : ℕ} (hn : 9 ≤ n) : ¬ V n := by
  obtain ⟨_, _, K, hs, _, hf⟩ := failureCounts (n := n) (k := n + 1) le_rfl (by omega)
  exact fun hv ↦ hf (hv K hs)

/-- Transfer of the ninth-order theorem to both order thresholds.
The unconditional result is `orderClassification` below. -/
theorem orderBoundary (hp : P 9) (n : ℕ) :
    (V n ↔ n ≤ 8) ∧ (P n ↔ n ≤ 9) := by
  have hv (h : n ≤ 8) : V n := by
    rcases lt_or_eq_of_le h with h | rfl
    · exact rawThroughSeven (by omega)
    · exact raw_even_of_monic_succ (by decide) hp
  refine ⟨⟨fun h ↦ le_of_not_gt (fun hn ↦ not_V hn h), hv⟩,
    fun h ↦ le_of_not_gt (fun hn ↦ not_P hn h), ?_⟩
  intro hn
  rcases lt_or_eq_of_le hn with h | rfl
  · exact (hv (by omega)).monic
  · exact hp

end SPR.General.Direct
