import SPR.General.Pole.Both
import SPR.General.Pole.Supports

/-!
# Freely translating a sparse obstruction

Fast extensions leave every moving power where it is. After the target
upper padding is in place, slow extensions shift all powers together.
The initial degree and both padding lengths are unrestricted.
-/

namespace SPR.General.Pole

variable {d n : ℕ}

/-- A support described by physical exponents, with the leading power fixed. -/
def Moving (K : Box d) (S : Set ℕ) : Prop :=
  ∀ i, K.lower i < K.upper i ↔ (i : ℕ) ∈ S

private theorem fast_moving {K : Box d} {S : Set ℕ} (hb : ∀ i ∈ S, i < d)
    (hs : Moving K S) {δ : ℝ} (hd : 0 < δ) :
    Moving (fast K δ hd) S := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    have h : d ∉ S := fun h ↦ (hb _ h).false
    simp [fast, h]
  | cast j =>
    simp only [fast, Fin.snoc_castSucc, Fin.val_castSucc, div_lt_div_iff_of_pos_right hd]
    exact hs j

private theorem high_padding {K : Box d} (hs : K.Stable) (hk : K.BlocksEnds)
    {S : Set ℕ} (hb : ∀ i ∈ S, i < d) (h : Moving K S) (hn : d ≤ n) :
    ∃ B : Box n, B.Stable ∧ B.BlocksEnds ∧ Moving B S := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨K, hs, hk, h⟩
  | succ m hm ih =>
    obtain ⟨B, hb', he, hm'⟩ := ih
    obtain ⟨δ, hd, hs', he'⟩ := next_fast hb' he
    exact ⟨fast B δ hd, hs', he', fast_moving (fun i hi ↦ (hb i hi).trans_le hm) hm' hd⟩

private theorem low_padding {K : Box d} (hs : K.Stable) (hk : K.BlocksPole)
    {S : Set ℕ} (h : Moving K S) (p : ℕ) :
    ∃ B : Box (d + p), B.Stable ∧ B.BlocksPole ∧
      ∀ i, B.lower i < B.upper i ↔ ∃ j ∈ S, (i : ℕ) = p + j := by
  induction p with
  | zero =>
    refine ⟨K, hs, hk, fun i ↦ ?_⟩
    simp [h i]
  | succ p ih =>
    obtain ⟨B, hb, he, hm⟩ := ih
    obtain ⟨δ, _, hs', hk'⟩ := next hb he
    refine ⟨B.slow δ, hs', hk', fun i ↦ ?_⟩
    induction i using Fin.cases with
    | zero =>
      simp only [Box.slow, slowCoeffs, Fin.cons_zero, lt_self_iff_false, Fin.val_zero]
      simp [Nat.succ_add]
    | succ i =>
      simp only [Box.slow, slowCoeffs, Fin.cons_succ, Fin.val_succ, hm i,
        Nat.succ_add, Nat.succ.injEq]

/-- At every allowed translation there is a whole failing box, with precisely
the translated support. All other positions, including inserted ones, are fixed. -/
theorem translate {K : Box d} (hs : K.Stable) (hk : K.BlocksEnds)
    {S : Set ℕ} (hb : ∀ i ∈ S, i < d) (h : Moving K S)
    (p : ℕ) (hn : d + p ≤ n) :
    ∃ B : Box n, B.Stable ∧ (∀ i, B.lower i < B.upper i ↔
      ∃ j ∈ S, (i : ℕ) = p + j) ∧ ¬ B.Solvable := by
  obtain ⟨B, hs', hk', h'⟩ := high_padding hs hk hb h (show d ≤ n - p by omega)
  have hl := low_padding hs' hk'.pole h' p
  rw [Nat.sub_add_cancel (by omega : p ≤ n)] at hl
  obtain ⟨J, hj, hjk, hm⟩ := hl
  exact ⟨J, hj, hm, excludes hj hjk⟩

end SPR.General.Pole
