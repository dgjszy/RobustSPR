import SPR.General.RowDuality

/-!
# Strict negativity in all coefficient columns

If every nonzero real vector has negative pairing with some row,
the convex hull of the rows intersects the open negative orthant.
Only one row per dimension is needed for conic combinations. Neither
compactness of the rows nor inclusion of endpoint rows is required.
-/

namespace SPR.General.Witness

open Set

variable {n : ℕ} {s : Set (RowSpace n)}

theorem functional_coordinates (f : StrongDual ℝ (RowSpace n)) (r : RowSpace n) :
    f r = rowDot r (fun i ↦ f (Pi.single i 1)) := by
  have hr : r = ∑ i : Fin (n + 1), r i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hr]
  simp [rowDot]

private theorem hull_negative
    (h : ∀ b : RowSpace n, b ≠ 0 → ∃ r ∈ s, rowDot r b < 0) :
    ∃ v ∈ convexHull ℝ s, ∀ i, v i < 0 := by
  let N : Set (RowSpace n) := {v | ∀ i, v i < 0}
  have hc : Convex ℝ N := by
    intro x hx y hy a b ha hb he i
    exact convex_Iio (0 : ℝ) (hx i) (hy i) ha hb he
  have ho : IsOpen N := by
    simp only [N, setOf_forall]
    exact isOpen_iInter_of_finite (fun i ↦ isOpen_lt (continuous_apply i) continuous_const)
  by_contra! hno
  have hd : Disjoint N (convexHull ℝ s) := by
    refine disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨i, hi⟩ := hno v hv'
    exact hi.not_gt (hv i)
  obtain ⟨f, u, hl, hr⟩ := geometric_hahn_banach_open hc ho (convex_convexHull ℝ s) hd
  let x : RowSpace n := fun _ ↦ -1
  have hx : x ∈ N := fun _ ↦ neg_one_lt_zero
  have hu : 0 ≤ u := by
    by_contra! hu
    have hv := hl x hx
    let t := u / f x
    have ht : 0 < t := div_pos_of_neg_of_neg hu (hv.trans hu)
    have hb := hl (t • x) (fun i ↦ mul_neg_of_pos_of_neg ht (hx i))
    rw [map_smul, smul_eq_mul, show t * f x = u from div_mul_cancel₀ _ (hv.trans hu).ne] at hb
    exact lt_irrefl _ hb
  let b : RowSpace n := fun i ↦ f (Pi.single i 1)
  have hb : b ≠ 0 := by
    intro he
    have hv (r : RowSpace n) : f r = 0 := by
      rw [functional_coordinates]
      change rowDot r b = 0
      simp [he, rowDot]
    have hx0 : x ≠ 0 := by
      intro he
      have := congrFun he 0
      simp [x] at this
    obtain ⟨r, hr', _⟩ := h x hx0
    have ht := (hl x hx).trans_le (hr r (subset_convexHull ℝ s hr'))
    rw [hv, hv] at ht
    exact lt_irrefl _ ht
  obtain ⟨r, hr', ht⟩ := h b hb
  have h0 := hu.trans (hr r (subset_convexHull ℝ s hr'))
  rw [functional_coordinates] at h0
  exact ht.not_ge h0

theorem dependence (r : Fin (n + 2) → RowSpace n) :
    ∃ v : Fin (n + 2) → ℝ, ∑ i, v i • r i = 0 ∧ ∃ j, 0 < v j := by
  have hd : ¬ LinearIndependent ℝ r := by
    intro hi
    have h := hi.fintype_card_le_finrank
    simp at h
  obtain ⟨v, hv, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hd
  rcases lt_or_gt_of_ne hj with hx | hx
  · refine ⟨-v, ?_, j, neg_pos.mpr hx⟩
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hv, neg_zero]
  · exact ⟨v, hv, j, hx⟩

/-- A redundant row can be dropped while retaining the original vector
and nonnegative weights. The sum of the new weights need not equal one. -/
private theorem reduce (r : Fin (n + 2) → RowSpace n) (w : Fin (n + 2) → ℝ)
    (hw : ∀ i, 0 < w i) :
    ∃ (j : Fin (n + 2)) (u : Fin (n + 1) → ℝ), (∀ i, 0 ≤ u i) ∧
      (∑ i, u i • r (j.succAbove i)) = ∑ i, w i • r i := by
  obtain ⟨v, hv, i, hi⟩ := dependence r
  let T := Finset.univ.filter fun j ↦ 0 < v j
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image T (fun k ↦ w k / v k)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hj' := (Finset.mem_filter.mp hj).2
  let t := w j / v j
  let a (k) := w k - t * v k
  have ha (k) : 0 ≤ a k := by
    apply sub_nonneg.mpr
    by_cases hk : 0 < v k
    · exact (le_div_iff₀ hk).mp (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_pos (hw j) hj').le
        (le_of_not_gt hk)).trans (hw k).le
  have hz : a j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hj'.ne').symm
  have he : (∑ k, a k • r k) = ∑ k, w k • r k := by
    simp only [a, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      hv, smul_zero, sub_zero]
  rw [Fin.sum_univ_succAbove _ j, hz, zero_smul, zero_add] at he
  exact ⟨j, fun k ↦ a (j.succAbove k), fun _ ↦ ha _, he⟩

/-- A list of at most n+1 actual tests with a strictly negative weighted
sum in every coordinate. The individual rows need not be negative. -/
theorem short_negative (h : ∀ b : RowSpace n, b ≠ 0 → ∃ r ∈ s, rowDot r b < 0) :
    ∃ k : ℕ, k ≤ n + 1 ∧ ∃ (r : Fin k → RowSpace n) (w : Fin k → ℝ),
      (∀ i, r i ∈ s) ∧ (∀ i, 0 ≤ w i) ∧ ∀ j, (∑ i, w i • r i) j < 0 := by
  obtain ⟨v, hv, hn⟩ := hull_negative h
  obtain ⟨k, hk, r, w, hr, _, hw, _, he⟩ := convexHull_positive_fin hv
  simp only [Module.finrank_pi, Fintype.card_fin] at hk
  rcases lt_or_eq_of_le hk with hk | rfl
  · exact ⟨k, Nat.le_of_lt_succ hk, r, w, hr, fun i ↦ (hw i).le, he.symm ▸ hn⟩
  · obtain ⟨j, u, hu, he'⟩ := reduce r w hw
    refine ⟨_, le_rfl, fun i ↦ r (j.succAbove i), u, fun _ ↦ hr _, hu, ?_⟩
    rw [he', he]
    exact hn

end SPR.General.Witness
