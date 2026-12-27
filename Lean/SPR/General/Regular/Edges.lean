import SPR.General.Regular.Chain
import SPR.General.Loss.Width

/-!
# Actual parity edges of boxes with a possibly variable leading term

The two Booleans select the high or low axis value at all positive
frequencies. The ordinary coefficient differences include index n.
Every selected pair is an actual source, without normalization.
-/

namespace SPR.General.Regular

open Polynomial WideBoxes RadiusBound

variable {n : ℕ} {K : RawBox n} {b a : ℝ[X]}

noncomputable section

/-- The actual polynomial attaining both chosen axis endpoints. -/
def vertex (K : RawBox n) (e o : Bool) : ℝ[X] :=
  polynomial fun j ↦
    if (if j.val % 2 = 0 then e else o) == (j.val / 2 % 2 == 0)
    then K.upper j else K.lower j

theorem vertex_coeff (K : RawBox n) (e o : Bool) (j : Fin (n + 1)) :
    (vertex K e o).coeff j =
      if (if j.val % 2 = 0 then e else o) == (j.val / 2 % 2 == 0)
      then K.upper j else K.lower j := polynomial_coeff _ j

theorem vertex_mem (K : RawBox n) (e o : Bool) : K.Contains (vertex K e o) := by
  apply K.contains_polynomial
  intro i
  split_ifs <;> first | exact ⟨K.ordered _, le_rfl⟩ | exact ⟨le_rfl, K.ordered _⟩

/-- The chosen edge on a single axis. -/
def edge (K : RawBox n) (odd high : Bool) : ℝ[X] :=
  Loss.axial odd (vertex K high high)

/-- Actual full lengths, as a polynomial in the squared frequency. -/
def spanPoly (K : RawBox n) (odd : Bool) : ℝ[X] :=
  edge K odd true - edge K odd false

private theorem agree (K : RawBox n) (e o u v : Bool) {i : ℕ} (hi : n < i) :
    (vertex K e o).coeff i = (vertex K u v).coeff i := by
  rw [coeff_eq_zero_of_natDegree_lt ((vertex_mem K e o).1.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt ((vertex_mem K u v).1.trans_lt hi)]

theorem vertex_axis (K : RawBox n) (odd e o : Bool) :
    Loss.axial odd (vertex K e o) = edge K odd (if odd then o else e) := by
  ext k
  rw [edge, Loss.axial_coeff, Loss.axial_coeff]
  congr 1
  by_cases hk : 2*k + odd.toNat < n + 1
  · let j : Fin (n + 1) := ⟨2*k + odd.toNat, hk⟩
    change (vertex K e o).coeff j = (vertex K _ _).coeff j
    rw [vertex_coeff, vertex_coeff]
    cases odd
    · have he : j.val % 2 = 0 := by dsimp [j]; omega
      simp only [he, if_true, Bool.false_eq_true, if_false]
    · have ho : j.val % 2 ≠ 0 := by dsimp [j]; omega
      simp only [if_neg ho, if_true]
  exact agree K _ _ _ _ (by omega)

theorem vertex_even (K : RawBox n) (e o : Bool) :
    evenAxis (vertex K e o) = edge K false e := vertex_axis K false e o

theorem vertex_odd (K : RawBox n) (e o : Bool) :
    oddAxis (vertex K e o) = edge K true o := vertex_axis K true e o

theorem span_coeff (K : RawBox n) (odd : Bool) (k : ℕ) :
    (spanPoly K odd).coeff k =
      if hk : 2*k + odd.toNat < n + 1 then
        K.upper ⟨2*k + odd.toNat, hk⟩ - K.lower ⟨2*k + odd.toNat, hk⟩ else 0 := by
  rw [spanPoly, coeff_sub, edge, edge, Loss.axial_coeff, Loss.axial_coeff]
  split
  · rename_i hk
    let j : Fin (n + 1) := ⟨2*k + odd.toNat, hk⟩
    change (-1)^k * (vertex K true true).coeff j - (-1)^k * (vertex K false false).coeff j =
      K.upper j - K.lower j
    have hj : j.val / 2 = k := by cases odd <;> dsimp [j] <;> omega
    rw [vertex_coeff, vertex_coeff, hj]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
    · simp [h, (Nat.odd_iff.mpr h).neg_one_pow, sub_eq_add_neg, add_comm]
  · rw [agree K true true false false (by omega), sub_self]

theorem span_nonneg (K : RawBox n) (odd : Bool) (k : ℕ) :
    0 ≤ (spanPoly K odd).coeff k := by
  rw [span_coeff]
  split
  · exact sub_nonneg.mpr (K.ordered _)
  · exact le_rfl

theorem Weak.span_pos (H : Weak K b) (odd : Bool) {t : ℝ} (ht : 0 < t) :
    0 < (spanPoly K odd).eval t := by
  have hn := H.order
  have ha := RawBox.both_parities (by omega) H.stable H.failed
  have hr : ∃ j : Fin (n + 1), j.val % 2 = odd.toNat ∧ K.lower j < K.upper j := by
    cases odd
    · exact ha.1
    · exact ha.2
  obtain ⟨j, hj, hp⟩ := hr
  let k := j.val / 2
  have he : 2*k + odd.toNat = j.val := by dsimp [k]; omega
  have hk : 2*k + odd.toNat < n + 1 := he ▸ j.isLt
  have hh : 0 < (spanPoly K odd).coeff k := by
    rw [span_coeff, dif_pos hk, show (⟨_, hk⟩ : Fin (n + 1)) = j by exact Fin.ext he]
    exact sub_pos.mpr hp
  rw [eval_eq_sum_range]
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (span_nonneg K odd i) (pow_nonneg ht.le _)) ?_
  exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hh.ne')),
    mul_pos hh (pow_pos ht _)⟩

theorem Weak.edge_lt (H : Weak K b) (odd : Bool) {t : ℝ} (ht : 0 < t) :
    (edge K odd false).eval t < (edge K odd true).eval t := by
  simpa only [spanPoly, eval_sub, sub_pos] using H.span_pos odd ht

private theorem choose_end {k : ℕ} {x l u y : ℝ} (hy : y ≠ 0)
    (h : (0 < (-1 : ℝ) ^ k * y → x = l) ∧ ((-1 : ℝ) ^ k * y < 0 → x = u)) :
    x = if decide (y < 0) == (k % 2 == 0) then u else l := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [(Nat.even_iff.mpr hk).neg_one_pow, one_mul] at h
    rcases lt_or_gt_of_ne hy with hn | hp
    · simpa [hk, hn] using h.2 hn
    · simpa [hk, hp.not_gt] using h.1 hp
  · rw [(Nat.odd_iff.mpr hk).neg_one_pow, neg_one_mul] at h
    rcases lt_or_gt_of_ne hy with hn | hp
    · simpa [hk, hn] using h.1 (neg_pos.mpr hn)
    · simpa [hk, hp.not_gt] using h.2 (neg_neg_of_pos hp)

theorem Contact.vertex_eq {w l : ℝ} (R : Contact K b a w l) (H : Weak K b) :
    a = vertex K (decide ((evenAxis b).eval (w^2) < 0))
      (decide ((oddAxis b).eval (w^2) < 0)) := by
  obtain ⟨he, ho⟩ := H.axes R.mem R.pos R.zero
  ext i
  by_cases hi : i < n + 1
  · let j : Fin (n + 1) := ⟨i, hi⟩
    change a.coeff j = (vertex K _ _).coeff j
    rw [vertex_coeff]
    have hh := RawBox.extreme_at_contact H.pair R.mem R.pos.ne' R.zero j
    by_cases hj : j.val % 2 = 0
    · simp only [if_pos hj] at hh ⊢
      exact choose_end he hh
    · simp only [if_neg hj] at hh ⊢
      have hp := sq_pos_of_pos R.pos
      have hsg : w^2 * (oddAxis b).eval (w^2) < 0 ↔ (oddAxis b).eval (w^2) < 0 :=
        ⟨fun h ↦ neg_of_mul_neg_right h hp.le, mul_neg_of_pos_of_neg hp⟩
      simpa only [hsg] using choose_end (mul_ne_zero hp.ne' ho) hh
  · rw [coeff_eq_zero_of_natDegree_lt (R.mem.1.trans_lt (by omega : n < i)),
      coeff_eq_zero_of_natDegree_lt ((vertex_mem K _ _).1.trans_lt (by omega : n < i))]

end

end SPR.General.Regular
