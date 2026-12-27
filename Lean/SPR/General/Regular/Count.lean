import SPR.General.Regular.Tests
import SPR.General.FiniteContactMoment

/-!
# Exact count and orientation for every shortest certificate

Compare the determinant of the higher direction with an arbitrary
monic polynomial of degree n. Their leading terms can be cancelled,
so the determinant lifting theorem evaluates the difference with
total zero. A polynomial vanishing at all tested nodes gives the lower
bound. Leaving out just one node fixes its orientation.
-/

namespace SPR.General.Regular

open Polynomial WideBoxes

variable {n k : ℕ} {K : RawBox n} {b h : ℝ[X]}

/-- Replace the highest-degree determinant by a prescribed monic polynomial. -/
theorem Full.comparison (H : Full K b h) {P : ℝ[X]} (hp : P.Monic)
    (hd : P.natDegree = n) :
    ∃ f : ℝ[X], f.natDegree ≤ n ∧
      Loss.det b f = Loss.det b h - C ((Loss.det b h).coeff n) * P := by
  apply H.lift
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hn := H.order
  rw [coeff_sub, coeff_C_mul]
  rcases (show n ≤ i by omega).eq_or_lt with rfl | ht
  · rw [← hd, coeff_natDegree (p := P), hp.leadingCoeff, mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (H.det_bound.trans_lt ht),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt ht), mul_zero, sub_zero]

namespace Tests

variable (T : Tests K k)

/-- The used squared frequencies, merging repetitions and ignoring zero weights. -/
noncomputable def nodes (T : Tests K k) : Finset ℝ :=
  (Finset.univ.filter (fun i ↦ 0 < T.weight i)).image (fun i ↦ T.freq i ^ 2)

private theorem match_at (H : Full K b h) {P f : ℝ[X]}
    (he : Loss.det b f = Loss.det b h - C ((Loss.det b h).coeff n) * P)
    (i : Fin k) (hz : P.eval (T.freq i ^ 2) = 0) :
    T.weight i * Segment.pairing (T.source i) f (T.freq i) =
      T.weight i * Segment.pairing (T.source i) h (T.freq i) := by
  by_cases hi : T.weight i = 0
  · simp [hi]
  obtain ⟨l, heq⟩ := T.contact H i hi
  rw [heq.test, heq.test, he, eval_sub, eval_mul, hz, mul_zero, sub_zero]

/-- The lower bound concerns distinct positive frequencies with strictly
positive weight, for every size and every choice of actual sources. -/
theorem count (H : Full K b h) : n + 1 ≤ T.nodes.card := by
  by_contra! hlt
  let P : ℝ[X] := X ^ (n - T.nodes.card) * ∏ x ∈ T.nodes, (X - C x)
  have hp : P.Monic := (monic_X_pow _).mul (monic_prod_X_sub_C (fun x ↦ x) T.nodes)
  have hd : P.natDegree = n := by
    unfold P
    rw [natDegree_mul (monic_X_pow _).ne_zero (monic_prod_X_sub_C (fun x ↦ x) T.nodes).ne_zero,
      natDegree_X_pow, natDegree_finsetProd_X_sub_C_eq_card]
    omega
  obtain ⟨f, hf, he⟩ := H.comparison hp hd
  have hz : T.total f = T.total h := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : T.weight i = 0
    · simp [hi]
    have hi' : T.freq i ^ 2 ∈ T.nodes := Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (T.nonneg i).lt_of_ne (Ne.symm hi)⟩, rfl⟩
    apply T.match_at H he i
    simp only [P, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_eq_zero hi' (sub_self _), mul_zero]
  rw [T.zero H hf] at hz
  exact (T.high_pos H).ne hz

include T in
theorem length (H : Full K b h) : n + 1 ≤ k :=
  (T.count H).trans (Finset.card_image_le.trans
    ((Finset.card_filter_le _ _).trans (by simp)))

end Tests

namespace Tests

variable (T : Tests K (n + 1))

/-- Isolate the contribution of row i by vanishing at every other row. -/
theorem orientation (H : Full K b h) (i : Fin (n + 1)) :
    0 < T.weight i ∧ ∃ l, Contact K b (T.source i) (T.freq i) l ∧
      0 < l * nodeDenominator (fun j ↦ T.freq j ^ 2) i := by
  let x (j) := T.freq j ^ 2
  let s := Finset.univ.erase i
  let P : ℝ[X] := ∏ j ∈ s, (X - C (x j))
  have hp : P.Monic := monic_prod_X_sub_C x s
  have hd : P.natDegree = n := by
    rw [show P = ∏ j ∈ s, (X - C (x j)) from rfl, natDegree_finsetProd_X_sub_C_eq_card]
    simp [s]
  obtain ⟨f, hf, he⟩ := H.comparison hp hd
  have hz : 0 < T.total h - T.total f := by rw [T.zero H hf, sub_zero]; exact T.high_pos H
  unfold total at hz
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i] at hz
  · have hi : T.weight i ≠ 0 := by intro he; simp [he] at hz
    obtain ⟨l, R⟩ := T.contact H i hi
    have hpos := (T.nonneg i).lt_of_ne (Ne.symm hi)
    refine ⟨hpos, l, R, ?_⟩
    have hev : P.eval (T.freq i ^ 2) = nodeDenominator x i := by
      simp [P, eval_prod, nodeDenominator, s, x]
    rw [R.test, R.test, he, eval_sub, eval_mul, eval_C, hev] at hz
    have hs : 0 < T.weight i * T.freq i ^ 2 * (Loss.det b h).coeff n :=
      mul_pos (mul_pos hpos (sq_pos_of_pos (T.pos i))) H.det_top
    apply pos_of_mul_pos_right _ hs.le
    change 0 < _ * (l * nodeDenominator x i)
    linarith only [hz]
  · intro j _ hji
    apply sub_eq_zero.mpr
    symm
    apply T.match_at H he
    have hj : j ∈ s := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero hj (sub_self _)
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

theorem distinct (H : Full K b h) : Function.Injective T.freq := by
  intro i j he
  by_contra h
  obtain ⟨_, _, _, hp⟩ := T.orientation H i
  have hn := right_ne_zero_of_mul hp.ne'
  exact hn (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩)
    (by simp [he]))

end Tests

end SPR.General.Regular
