import SPR.General.Witness.Separation

/-!
# Removing one row at a zero of the convex hull

Replace one coordinate of each row by one. A linear dependence now
preserves total mass and all other coordinates. Choose its sign to
decrease the omitted coordinate. Move until at least one weight vanishes.
Thus a zero combination of n+2 rows can be replaced by at most n+1
rows with a nonpositive sum and the same positive total mass.
-/

namespace SPR.General.Witness

open Set

variable {n : ℕ}

private theorem mass_direction (r : Fin (n + 2) → RowSpace n) :
    ∃ v : Fin (n + 2) → ℝ, (∑ i, v i) = 0 ∧ (∃ i, 0 < v i) ∧
      ∀ j, 0 ≤ ∑ i, v i * r i j := by
  obtain ⟨v, hv, k, hk⟩ := dependence (fun i ↦ Function.update (r i) 0 1)
  have hs : (∑ i, v i) = 0 := by
    simpa [Finset.sum_apply] using congrFun hv 0
  have ht (j : Fin (n + 1)) (hj : j ≠ 0) : (∑ i, v i * r i j) = 0 := by
    simpa [Finset.sum_apply, Function.update_of_ne hj] using congrFun hv j
  rcases le_total 0 (∑ i, v i * r i 0) with h | h
  · refine ⟨v, hs, ⟨k, hk⟩, fun j ↦ ?_⟩
    by_cases hj : j = 0
    · exact hj.symm ▸ h
    · exact (ht j hj).ge
  · have hi : ∃ i, v i < 0 := by
      by_contra! hh
      exact hs.not_gt (Finset.sum_pos' (fun i _ ↦ hh i) ⟨k, Finset.mem_univ _, hk⟩)
    obtain ⟨i, hi⟩ := hi
    refine ⟨-v, by simp [hs], ⟨i, neg_pos.mpr hi⟩, fun j ↦ ?_⟩
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_nonneg]
    by_cases hj : j = 0
    · exact hj.symm ▸ h
    · exact (ht j hj).le

private theorem drop_one (r : Fin (n + 2) → RowSpace n) (w : Fin (n + 2) → ℝ)
    (hw : ∀ i, 0 < w i) (hs : (∑ i, w i) = 1) (hz : ∑ i, w i • r i = 0) :
    ∃ (j : Fin (n + 2)) (u : Fin (n + 1) → ℝ), (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = 1 ∧
      ∀ k, (∑ i, u i * r (j.succAbove i) k) ≤ 0 := by
  obtain ⟨v, hv, ⟨i, hi⟩, hd⟩ := mass_direction r
  let T := Finset.univ.filter fun j ↦ 0 < v j
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image T (fun k ↦ w k / v k)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hj' := (Finset.mem_filter.mp hj).2
  let t := w j / v j
  have ht : 0 < t := div_pos (hw j) hj'
  let a (k) := w k - t * v k
  have ha (k) : 0 ≤ a k := by
    apply sub_nonneg.mpr
    by_cases hk : 0 < v k
    · exact (le_div_iff₀ hk).mp (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hk)).trans (hw k).le
  have h0 : a j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hj'.ne').symm
  have he : ∑ k, a k = 1 := by
    simp only [a, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, hv, mul_zero, sub_zero]
  rw [Fin.sum_univ_succAbove _ j, h0, zero_add] at he
  refine ⟨j, fun k ↦ a (j.succAbove k), fun _ ↦ ha _, he, fun k ↦ ?_⟩
  have hl : ∑ i, a i * r i k ≤ 0 := by
    have hsum : (∑ i, w i * r i k) = 0 := by simpa [Finset.sum_apply] using congrFun hz k
    simp only [a, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg ht.le (hd k))
  rwa [Fin.sum_univ_succAbove _ j, h0, zero_mul, zero_add] at hl

/-- Unlike the strict negative alternative, the result preserves total mass. -/
theorem short_nonpositive {s : Set (RowSpace n)} (h : (0 : RowSpace n) ∈ convexHull ℝ s) :
    ∃ k : ℕ, k ≤ n + 1 ∧ ∃ (r : Fin k → RowSpace n) (w : Fin k → ℝ),
      (∀ i, r i ∈ s) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j, (∑ i, w i * r i j) ≤ 0 := by
  obtain ⟨k, hk, r, w, hr, _, hw, hs, he⟩ := convexHull_positive_fin h
  simp only [Module.finrank_pi, Fintype.card_fin] at hk
  rcases lt_or_eq_of_le hk with hk | rfl
  · refine ⟨k, Nat.le_of_lt_succ hk, r, w, hr, fun i ↦ (hw i).le, hs, fun j ↦ ?_⟩
    exact le_of_eq (by simpa [Finset.sum_apply] using congrFun he j)
  · obtain ⟨j, u, hu, he', ht⟩ := drop_one r w hw hs he
    exact ⟨_, le_rfl, fun i ↦ r (j.succAbove i), u, fun _ ↦ hr _, hu, he', ht⟩

end SPR.General.Witness
