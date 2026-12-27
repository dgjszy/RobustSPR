import SPR.General.Pole.Propagation

/-!
# Support calculus for ordinary monic boxes

Existence of a failing box is upward closed in its set of moving powers.
A stronger obstruction allowing one pole keeps precisely the same distances
from the leading power after every slow extension.
-/

namespace SPR.General

open Polynomial

variable {n : ℕ}

/-- The original common-numerator problem for one monic independent box. -/
def Box.Solvable (K : Box n) : Prop :=
  ∃ b : ℝ[X], b.natDegree = n ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w

/-- The moving powers are exactly the indicated subset. -/
def Box.Supports (K : Box n) (S : Finset (Fin n)) : Prop :=
  ∀ i, K.lower i < K.upper i ↔ i ∈ S

/-- A counterexample with exactly the given moving positions. -/
def FailsAt (S : Finset (Fin n)) : Prop :=
  ∃ K : Box n, K.Stable ∧ K.Supports S ∧ ¬ K.Solvable

/-- Open only selected positions inside a slightly larger, stable independent box. -/
theorem FailsAt.mono {S T : Finset (Fin n)} (h : FailsAt S) (hst : S ⊆ T) :
    FailsAt T := by
  classical
  obtain ⟨K, hs, hpos, hno⟩ := h
  obtain ⟨J, hj, _, hout⟩ := K.exists_rational_outer hs
  let L : Box n := {
    lower := fun i ↦ if i ∈ T then J.lower i else K.lower i
    upper := fun i ↦ if i ∈ T then J.upper i else K.upper i
    ordered := fun i ↦ by
      split
      · exact J.ordered i
      · exact K.ordered i }
  have hKL (a) (ha : K.Contains a) : L.Contains a := by
    refine ⟨ha.1, ha.2.1, fun i ↦ ?_⟩
    by_cases hi : i ∈ T
    · simp only [L, if_pos hi]
      exact ⟨(hout i).1.le.trans (ha.2.2 i).1, (ha.2.2 i).2.trans (hout i).2.le⟩
    · simpa only [L, if_neg hi] using ha.2.2 i
  refine ⟨L, ?_, ?_, ?_⟩
  · intro a ha
    apply hj
    refine ⟨ha.1, ha.2.1, fun i ↦ ?_⟩
    have hv := ha.2.2 i
    by_cases hi : i ∈ T
    · simpa only [L, if_pos hi] using hv
    · simp only [L, if_neg hi] at hv
      exact ⟨(hout i).1.le.trans hv.1, hv.2.trans (hout i).2.le⟩
  · intro i
    by_cases hi : i ∈ T
    · have hw := ((hout i).1.trans_le (K.ordered i)).trans (hout i).2
      simp [L, hi, hw]
    · have hv : i ∉ S := fun h ↦ hi (hst h)
      simp [L, hi, hpos i, hv]
  · rintro ⟨b, hd, hb⟩
    exact hno ⟨b, hd, fun a ha ↦ hb a (hKL a ha)⟩

/-- Cardinalities between a known obstruction and the full monic box all occur. -/
theorem FailsAt.count {S : Finset (Fin n)} (h : FailsAt S) {k : ℕ}
    (hl : S.card ≤ k) (hu : k ≤ n) :
    ∃ T : Finset (Fin n), T.card = k ∧ FailsAt T := by
  obtain ⟨T, ht, _, hc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ S) hl (by simpa using hu)
  exact ⟨T, hc, h.mono ht⟩

namespace Pole

/-- Moving powers indexed by distance to the leading power. -/
def positions (n : ℕ) (D : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ n - (i : ℕ) ∈ D)

@[simp] theorem mem_positions (D : Finset ℕ) (i : Fin n) :
    i ∈ positions n D ↔ n - (i : ℕ) ∈ D := by simp [positions]

private theorem succ_positions (D : Finset ℕ) (hn : ∀ j ∈ D, j ≤ n) :
    positions (n+1) D = (positions n D).map (Fin.succEmb n) := by
  ext i
  induction i using Fin.cases with
  | zero =>
    have h : n+1 ∉ D := fun h ↦ (Nat.not_succ_le_self _) (hn _ h)
    simp [Finset.mem_map, h]
  | succ i => simp [Finset.mem_map]

private theorem slow_support {K : Box n} {D : Finset ℕ} (hn : ∀ j ∈ D, j ≤ n)
    (h : K.Supports (positions n D)) (δ : ℝ) :
    (K.slow δ).Supports (positions (n+1) D) := by
  rw [succ_positions D hn]
  intro i
  induction i using Fin.cases with
  | zero => simp [Box.slow, slowCoeffs, Finset.mem_map]
  | succ i => simp [Box.slow, slowCoeffs, Finset.mem_map, h i]

/-- A single seed excludes the original synthesis problem at every higher order,
keeping all old moving distances and introducing no other moving coefficients. -/
theorem tail {d : ℕ} {K : Box d} {D : Finset ℕ} (hs : K.Stable) (hk : K.BlocksPole)
    (hd : ∀ j ∈ D, j ≤ d) (hsupp : K.Supports (positions d D)) (hn : d ≤ n) :
    (positions n D).card = (positions d D).card ∧ FailsAt (positions n D) := by
  have ht (m : ℕ) (hm : d ≤ m) :
      (positions m D).card = (positions d D).card ∧
        ∃ B : Box m, B.Stable ∧ B.BlocksPole ∧ B.Supports (positions m D) := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨rfl, K, hs, hk, hsupp⟩
    | succ m hm ih =>
      obtain ⟨hc, B, hb, hp, hB⟩ := ih
      obtain ⟨δ, _, hδ, hpδ⟩ := next hb hp
      have hmax : ∀ j ∈ D, j ≤ m := fun j hj ↦ (hd j hj).trans hm
      refine ⟨?_, B.slow δ, hδ, hpδ, slow_support hmax hB δ⟩
      rw [succ_positions D hmax, Finset.card_map, hc]
  obtain ⟨hc, B, hb, hp, hB⟩ := ht n hn
  exact ⟨hc, B, hb, hB, excludes hb hp⟩

end Pole
end SPR.General
