import SPR.General.Witness.FixedHull

/-!
# Eliminating both compact endpoints

Each interior row is a positive multiple of one actual positive-frequency
test. The two end rows are nonnegative coordinate vectors. Replace them
by zero, and absorb the other normalizations into the weights. Some test
must retain positive weight since the original total mass is one.
-/

namespace SPR.General.Witness

open Polynomial WideBoxes Set

variable {n : ℕ} {K : RawBox n}

private theorem row_entry (r : RowSpace n) (k : Fin (n + 1)) :
    rowDot r (Pi.single k 1) = r k := by
  simp [rowDot, Pi.single_apply]

private theorem physical_entry (a : ℝ[X]) (ha : a.natDegree ≤ n) (w : ℝ)
    (j : Fin (n + 1)) :
    compactRow (n := n) a (w^2/(1+w^2)) j = moment a w j / (1+w^2)^n := by
  rw [← row_entry (compactRow (n := n) a _) j, rowDot_at_frequency ha,
    pairing_eq_sum_moments _ _ (natDegree_numeratorPoly_le _)]
  simp [Pi.single_apply]

private theorem actual_row {r : RowSpace n} (hr : r ∈ cornerRows K) :
    ∃ (i : Fin 4) (w c : ℝ), 0 < w ∧ 0 ≤ c ∧
      (∀ j : Fin (n + 1), c * moment (K.corner i) w j ≤ r j) ∧
      (c = 0 → ∃ j, 0 < r j) := by
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hr
  have ha := K.corner_contains i
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst x
    refine ⟨i, 1, 0, zero_lt_one, le_rfl, ?_, fun _ ↦ ⟨0, ?_⟩⟩
    · intro j
      rw [zero_mul, ← row_entry (compactRow (n := n) _ 0) j, rowDot_compactRow_zero]
      exact mul_nonneg (by rw [Pi.single_apply]; split <;> norm_num) (K.coeff_pos ha 0).le
    · rw [← row_entry (compactRow (n := n) _ 0) 0, rowDot_compactRow_zero,
        Pi.single_eq_same, one_mul]
      exact K.coeff_pos ha 0
  rcases lt_or_eq_of_le hx.2 with h' | h'
  · obtain ⟨w, hw, he⟩ := Loss.physical_point ⟨h, h'⟩
    have he' : |w| ^ 2 / (1 + |w| ^ 2) = x := by rwa [sq_abs]
    have hc : 0 < ((1+|w|^2)^n)⁻¹ := by positivity
    refine ⟨i, |w|, _, abs_pos.mpr (sq_pos_iff.mp hw), hc.le, fun j ↦ ?_,
      fun hz ↦ (hc.ne' hz).elim⟩
    rw [← he', physical_entry _ ha.1.le, inv_mul_eq_div]
  · subst x
    refine ⟨i, 1, 0, zero_lt_one, le_rfl, ?_, fun _ ↦ ⟨Fin.last n, ?_⟩⟩
    · intro j
      rw [zero_mul, ← row_entry (compactRow (n := n) _ 1) j, rowDot_compactRow_one ha.1.le]
      exact mul_nonneg (by rw [Pi.single_apply]; split <;> norm_num)
        (K.coeff_pos ha (Fin.last n)).le
    · rw [← row_entry (compactRow (n := n) _ 1) (Fin.last n),
        rowDot_compactRow_one ha.1.le, Pi.single_eq_same, one_mul]
      exact K.coeff_pos ha (Fin.last n)

/-- At most n+1 positive real frequency tests. Zero weights are allowed,
but at least one weight must be positive. There are no endpoint tests. -/
def FiniteObstruction (K : RawBox n) : Prop :=
  ∃ k : ℕ, k ≤ n + 1 ∧ ∃ (v : Fin k → Fin 4) (f w : Fin k → ℝ),
    (∀ i, 0 < f i) ∧ (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧
    ∀ j : Fin (n + 1), (∑ i, w i * moment (K.corner (v i)) (f i) j) ≤ 0

theorem obstruction_of_failure (hs : K.Stable) (hf : ¬ K.Solved) : FiniteObstruction K := by
  obtain ⟨k, hk, r, w, hr, hw, hs, hn⟩ := short_nonpositive (zero_hull hs hf)
  choose v f c hpos hc he hj using fun i ↦ actual_row (K := K) (hr i)
  refine ⟨k, hk, v, f, fun i ↦ w i * c i, hpos,
    fun i ↦ mul_nonneg (hw i) (hc i), ?_, fun j ↦ ?_⟩
  · by_contra! hno
    have hw' (i) : w i * c i = 0 :=
      (hno i).antisymm (mul_nonneg (hw i) (hc i))
    have hi : ∃ i, 0 < w i := by
      by_contra! h
      have ht := Finset.sum_nonpos (s := Finset.univ) (fun i _ ↦ h i)
      rw [hs] at ht
      exact zero_lt_one.not_ge ht
    obtain ⟨i, hi⟩ := hi
    obtain ⟨j, hj'⟩ := hj i ((mul_eq_zero.mp (hw' i)).resolve_left hi.ne')
    apply (hn j).not_gt
    apply Finset.sum_pos' _ ⟨i, Finset.mem_univ _, mul_pos hi hj'⟩
    intro l _
    have hh := mul_le_mul_of_nonneg_left (he l j) (hw l)
    rw [← mul_assoc, hw', zero_mul] at hh
    exact hh
  · refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (hn j)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (he i j) (hw i)

/-- Strict solutions necessarily have nonnegative coefficients. This makes
a nonpositive combination of actual tests incompatible with any solution. -/
theorem failure_of_obstruction (hs : K.Stable) (h : FiniteObstruction K) : ¬ K.Solved := by
  obtain ⟨k, _, v, f, w, _, hw, ⟨i, hi⟩, hn⟩ := h
  rintro ⟨b, hd, hb⟩
  have ha := K.contains_polynomial K.lower (fun j ↦ ⟨le_rfl, K.ordered j⟩)
  have hc := RawBox.zero_pos ha (hb _ ha 0)
  have hne : b ≠ 0 := by intro he; simp [he] at hc
  obtain ⟨p, hp, _⟩ := K.projective_of_contains ha
  have hnn := Pole.coeff_nonneg hp.1 hp.2.1 (K.stable_iff_projective.mp hs p hp)
    hd hne ((K.ratio_iff_projective b).mp hb _ hp)
  let A (i : Fin k) (j : Fin (n + 1)) := moment (K.corner (v i)) (f i) j
  have hlt : (∑ j : Fin (n + 1), b.coeff j * ∑ i, w i * A i j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hnn _) (hn j)
  have hpos (l : Fin k) : 0 < ∑ j : Fin (n + 1), b.coeff j * A l j := by
    have hm := K.corner_contains (v l)
    have hh := (Segment.frequencySPR_iff_pairing_pos (hs _ hm)).mp (hb _ hm) (f l)
    rwa [pairing_eq_sum_moments _ _ hd.le] at hh
  have ht : 0 < ∑ l, w l * ∑ j : Fin (n + 1), b.coeff j * A l j :=
    Finset.sum_pos' (fun l _ ↦ mul_nonneg (hw l) (hpos l).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (hpos i)⟩
  apply hlt.not_gt
  simp only [Finset.mul_sum] at ht ⊢
  rw [Finset.sum_comm]
  simpa only [mul_left_comm (b.coeff _)] using ht

end SPR.General.Witness
