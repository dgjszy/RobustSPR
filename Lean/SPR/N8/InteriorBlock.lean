import SPR.N8.OrderedContactRows

/-!
# An alternating block of eight interior contacts

The first and last factors of nine ordered rows have the same sign.
The physical zero row has negative factor, while the infinite row has
positive factor. Depending on the orientation, the first eight or the
last eight therefore form a strictly interior block starting positive.
-/

namespace SPR.N8

open Polynomial Set SPR.General

noncomputable section

/-- Nine increasing physical rows at a single weak reference. -/
structure NineRows (K : Box 8) (b : ℝ[X]) where
  row : Fin 9 → PhysicalContactRow K b
  orientation : ℝ
  ordered : StrictMono (fun i ↦ (row i).coordinate)
  alternating : ∀ i : Fin 9, 0 < orientation * ((-1 : ℝ) ^ (8 - (i : ℕ)) * (row i).factor)
  atZero : ∀ i, (row i).coordinate = 0 → (row i).factor < 0
  atOne : ∀ i, (row i).coordinate = 1 → 0 < (row i).factor

/-- Eight physical rows strictly inside the compactified interval,
with the first factor positive and the last factor negative. -/
structure InteriorEight (K : Box 8) (b : ℝ[X]) where
  row : Fin 8 → PhysicalContactRow K b
  ordered : StrictMono (fun i ↦ (row i).coordinate)
  inside : ∀ i, (row i).coordinate ∈ Ioo (0 : ℝ) 1
  alternating : ∀ i : Fin 8, 0 < (-1 : ℝ) ^ (i : ℕ) * (row i).factor

variable {K : Box 8} {b : ℝ[X]}

/-- Realize ordered scalar rows from an actual first-loss certificate. -/
theorem exists_nineRows (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate) :
    Nonempty (NineRows K (numeratorPoly D.weak)) := by
  obtain ⟨r, σ, h, ha, hz, ho⟩ := exists_ordered_physical_contactRows hs hf D
  exact ⟨⟨r, σ, h, ha, hz, ho⟩⟩

theorem NineRows.orientation_ne (R : NineRows K b) : R.orientation ≠ 0 := by
  intro h
  have hp := R.alternating 0
  simp [h] at hp

/-- An increasing nine-row certificate cannot use both endpoints. -/
theorem NineRows.not_both_ends (R : NineRows K b) :
    ¬ ((R.row 0).coordinate = 0 ∧ (R.row 8).coordinate = 1) := by
  rintro ⟨hz, ho⟩
  have p := R.alternating 0
  have q := R.alternating 8
  norm_num at p q
  exact (not_lt_of_ge (pos_of_mul_pos_left q (R.atOne 8 ho).le).le)
    (neg_of_mul_pos_left p (R.atZero 0 hz).le)

private theorem inner_of_extremes (r : Fin 8 → PhysicalContactRow K b)
    (h : StrictMono (fun i ↦ (r i).coordinate))
    (hz : 0 < (r 0).coordinate) (ho : (r 7).coordinate < 1) :
    ∀ i, (r i).coordinate ∈ Ioo (0 : ℝ) 1 :=
  fun i ↦ ⟨hz.trans_le (h.monotone (Fin.zero_le i)),
    lt_of_le_of_lt (h.monotone (Fin.le_last i)) ho⟩

/-- Select eight consecutive positive finite nodes, retaining the original members. -/
theorem NineRows.interiorEight (R : NineRows K b) : Nonempty (InteriorEight K b) := by
  rcases lt_or_gt_of_ne R.orientation_ne with hn | hp
  · let r (i : Fin 8) := R.row i.succ
    have h : StrictMono (fun i ↦ (r i).coordinate) :=
      fun _ _ hij ↦ R.ordered (Fin.succ_lt_succ_iff.mpr hij)
    have hz : 0 < (r 0).coordinate :=
      lt_of_le_of_lt (R.row 0).coordinate_mem.1 (R.ordered (show (0 : Fin 9) < 1 by decide))
    have ho : (r 7).coordinate < 1 := by
      refine lt_of_le_of_ne (r 7).coordinate_mem.2 (fun hh ↦ ?_)
      have p := R.alternating 8
      norm_num at p
      exact (mul_neg_of_neg_of_pos hn (R.atOne 8 hh)).not_ge p.le
    refine ⟨⟨r, h, inner_of_extremes r h hz ho, ?_⟩⟩
    intro i
    have hpow : (-1 : ℝ) ^ (8 - i.succ.val) = -((-1 : ℝ) ^ i.val) := by
      fin_cases i <;> norm_num
    have hneg := neg_of_mul_pos_right (R.alternating i.succ) hn.le
    rw [hpow, neg_mul] at hneg
    exact neg_neg_iff_pos.mp hneg
  · let r (i : Fin 8) := R.row i.castSucc
    have h : StrictMono (fun i ↦ (r i).coordinate) :=
      fun _ _ hij ↦ R.ordered (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hz : 0 < (r 0).coordinate := by
      refine lt_of_le_of_ne (r 0).coordinate_mem.1 (fun hh ↦ ?_)
      have p := R.alternating 0
      norm_num at p
      exact (mul_neg_of_pos_of_neg hp (R.atZero 0 hh.symm)).not_ge p.le
    have ho : (r 7).coordinate < 1 :=
      lt_of_lt_of_le (R.ordered (show (7 : Fin 9) < 8 by decide)) (R.row 8).coordinate_mem.2
    refine ⟨⟨r, h, inner_of_extremes r h hz ho, ?_⟩⟩
    intro i
    have hpow : (-1 : ℝ) ^ (8 - i.castSucc.val) = (-1 : ℝ) ^ i.val := by
      fin_cases i <;> norm_num
    have hpos := pos_of_mul_pos_right (R.alternating i.castSucc) hp.le
    rw [hpow] at hpos
    exact hpos

/-- Positive weights on the chosen support cancel every coefficient, including
the coefficient of degree eight. -/
theorem NineRows.positive_weights (R : NineRows K b) :
    ∃ w : Fin 9 → ℝ, (∀ i, 0 < w i) ∧
      ∑ i, w i • compactRow (n := 8) (R.row i).denominator (R.row i).coordinate = 0 :=
  exists_positive_rowWeights_of_orientation R.row R.ordered R.alternating

end

end SPR.N8
