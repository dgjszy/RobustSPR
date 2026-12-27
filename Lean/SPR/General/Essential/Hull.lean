import SPR.General.Essential.Balance

/-!
# Positive dependences on arbitrary subsets of the source box

The supporting weak vector removes one dimension before taking a
Carathéodory representation. The lower count from interpolation is
therefore exact, even with a vanishing end coefficient.
-/

namespace SPR.General.Essential

open Polynomial WideBoxes Set Regular

noncomputable section

variable {n : ℕ} {K : RawBox n} {b : ℝ[X]} {A : Set (RowSpace n)}

def rows (A : Set (RowSpace n)) : Set (RowSpace n) :=
  (fun p : RowSpace n × ℝ ↦ compactRow (n := n) (numeratorPoly p.1) p.2) ''
    (A ×ˢ Icc 0 1)

theorem nonnegative (H : Weak K b) {a : ℝ[X]} (ha : K.Contains a)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ rowDot (compactRow a x) (vec n b) := by
  rcases hx.2.eq_or_lt with rfl | hu
  · rw [rowDot_compactRow_one ha.1.le]
    exact mul_nonneg (Witness.weak_coefficients H.stable H.degree H.pair n)
      (K.coeff_pos ha (Fin.last n)).le
  obtain ⟨w, rfl⟩ := finite_compactification_surj hx.1 hu
  rw [rowDot_at_frequency ha.1.le, from_vec H.degree]
  exact div_nonneg (H.pair _ ha w) (by positivity)

/-- Failure on a compact subset in the compact test problem. -/
theorem from_hull (H : Weak K b) (hs : A ⊆ Icc K.lower K.upper)
    (hz : (0 : RowSpace n) ∈ convexHull ℝ (rows A)) :
    ∃ D : Balance K b, D.count = n + 1 ∧ D.support.card = n + 1 ∧
      ∀ i, vec n (D.node i).den ∈ A := by
  let f := rowFunctional (vec n b)
  have hn (r) (hr : r ∈ rows A) : 0 ≤ f r := by
    obtain ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩ := hr
    exact nonnegative H (K.contains_polynomial q
      (fun i ↦ ⟨(hs hq).1 i, (hs hq).2 i⟩)) hx
  have hf : f ≠ 0 := by
    have hd := H.order
    let i : Fin (n + 1) := ⟨1, by omega⟩
    have hp : 0 < vec n b i := inner H (j := 1) (by decide) (by omega)
    intro he
    have hh : f (Pi.single i 1) = 0 := by rw [he]; rfl
    exact hp.ne' (by simpa [f, rowDot, Pi.single_apply] using hh)
  have hk := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hk
  obtain ⟨k, hle, z, w, h, _, hsum, hzero⟩ := convexHull_zero_contacts hz f hn
  rw [hk] at hle
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨j, _⟩ := hne
  have node (i) : ∃ R : Node K b, R.row = z i ∧ vec n R.den ∈ A := by
    obtain ⟨⟨q, x⟩, ⟨hq, hx⟩, he⟩ := (h i).1
    have ha := K.contains_polynomial q (fun j ↦ ⟨(hs hq).1 j, (hs hq).2 j⟩)
    obtain ⟨R, hd, hr⟩ := node_of_zero H ha hx
      (show f (compactRow (numeratorPoly q) x) = 0 from (congrArg f he).trans (h i).2.1)
    refine ⟨R, by rw [Node.row, hd, hr]; exact he, ?_⟩
    rw [hd, show vec n (polynomial q) = q from funext (polynomial_coeff q)]
    exact hq
  choose R hr hm using node
  have ht (v : RowSpace n) : ∑ i, w i * rowDot (R i).row v = 0 := by
    simpa only [hr, map_sum, map_smul, smul_eq_mul, map_zero, rowFunctional_apply] using
      congrArg (rowFunctional v) hzero
  let D : Balance K b := ⟨k, j, R, w, fun i ↦ (h i).2.2, ht⟩
  have hl : D.support.card ≤ D.count := Finset.card_image_le.trans (by simp)
  have hc := D.size H
  change D.count ≤ n + 1 at hle
  exact ⟨D, le_antisymm hle (hc.trans hl), le_antisymm (hl.trans hle) hc, hm⟩

theorem separate (hc : IsCompact A) (h : (0 : RowSpace n) ∉ convexHull ℝ (rows A)) :
    ∃ v : RowSpace n, ∀ q ∈ A, ∀ x ∈ Icc (0 : ℝ) 1,
      0 < rowDot (compactRow (numeratorPoly q) x) v := by
  have hr : IsCompact (rows A) := (hc.prod isCompact_Icc).image (RawBox.continuous_row n)
  obtain ⟨f, d, hd, hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (isCompact_convexHull_of_isCompact hr).isClosed h
  refine ⟨fun i ↦ f (Pi.single i 1), fun q hq x hx ↦ ?_⟩
  rw [← Witness.functional_coordinates]
  exact (by simpa using hd : 0 < d).trans
    (hsep _ (subset_convexHull ℝ _ ⟨(q, x), ⟨hq, hx⟩, rfl⟩))

theorem exists_balance (H : Weak K b) :
    ∃ D : Balance K b, D.count = n + 1 ∧ D.support.card = n + 1 := by
  have hz : (0 : RowSpace n) ∈ convexHull ℝ (rows (Icc K.lower K.upper)) := by
    by_contra h
    obtain ⟨v, hv⟩ := separate isCompact_Icc h
    apply H.failed
    refine ⟨_, K.solution_of_rows H.stable v ?_⟩
    rintro _ ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩
    exact hv q hq x hx
  obtain ⟨D, hc, hm, _⟩ := from_hull H (Subset.refl _) hz
  exact ⟨D, hc, hm⟩

end

end SPR.General.Essential
