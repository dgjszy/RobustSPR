import SPR.N8.InteriorBlock

/-!
# Endpoint selection for the octic support

When the weak numerator vanishes at zero we use the zero row, even
if it also loses degree. Otherwise a degree drop selects the infinite
row. The eight consecutive interior contacts stay in the same box.
Their new weights are obtained by interpolation on all nine nodes.
-/

namespace SPR.N8

open Polynomial Set SPR.General

noncomputable section

private def physicalZeroRow {K : Box 8} (hs : K.Stable) {b : ℝ[X]}
    (hb₀ : b.coeff 0 = 0) (hb₁ : 0 < b.coeff 1) : PhysicalContactRow K b := by
  let a := monicPoly K.lower
  have ha : K.Contains a := K.contains_monicPoly _ (fun j ↦ ⟨le_rfl, K.ordered j⟩)
  have ha₀ : 0 < a.coeff 0 :=
    Hurwitz.hurwitz_coeff_pos (hs _ ha) (by rw [ha.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
  refine ⟨a, 0, -a.coeff 0 / b.coeff 1, ha, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · exact (div_neg_of_neg_of_pos (neg_neg_of_pos ha₀) hb₁).ne
  · exact zero_row_scalar hb₀ hb₁.ne'

private theorem physicalZeroRow_factor_neg {K : Box 8} (hs : K.Stable) {b : ℝ[X]}
    (hb₀ : b.coeff 0 = 0) (hb₁ : 0 < b.coeff 1) :
    (physicalZeroRow hs hb₀ hb₁).factor < 0 := by
  have ha := (physicalZeroRow hs hb₀ hb₁).member
  have ha₀ : 0 < (monicPoly K.lower).coeff 0 :=
    Hurwitz.hurwitz_coeff_pos (hs _ ha) (by rw [ha.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos ha₀) hb₁

private def physicalOneRow (K : Box 8) {b : ℝ[X]} (hd : b.natDegree ≤ 8)
    (hb₈ : b.coeff 8 = 0) (hb₇ : 0 < b.coeff 7) : PhysicalContactRow K b := by
  let a := monicPoly K.lower
  have ha : K.Contains a := K.contains_monicPoly _ (fun j ↦ ⟨le_rfl, K.ordered j⟩)
  exact ⟨a, 1, 1 / b.coeff 7, ha, ⟨zero_le_one, le_rfl⟩, (one_div_pos.mpr hb₇).ne',
    one_row_scalar ha.1 ha.2.1 hd hb₈ hb₇.ne'⟩

variable {K : Box 8} {b : ℝ[X]}

/-- Insert a negative zero row ahead of the eight interior rows. -/
theorem InteriorEight.prependZero (B : InteriorEight K b) (z : PhysicalContactRow K b)
    (hz : z.coordinate = 0) (hn : z.factor < 0) :
    ∃ R : NineRows K b, (R.row 0).coordinate = 0 ∧ (R.row 8).coordinate < 1 ∧
      R.orientation = -1 := by
  let r : Fin 9 → PhysicalContactRow K b := Fin.cons z B.row
  have hr : r 0 = z := rfl
  have hsucc (i : Fin 8) : r i.succ = B.row i := Fin.cons_succ _ _ _
  have he : (r 8).coordinate < 1 := by
    rw [show (8 : Fin 9) = (7 : Fin 8).succ by decide, hsucc]
    exact (B.inside 7).2
  have hm : StrictMono (fun i ↦ (r i).coordinate) := by
    intro i j hij
    change (r i).coordinate < (r j).coordinate
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      rw [hsucc]
      cases i using Fin.cases with
      | zero => rw [hr, hz]; exact (B.inside j).1
      | succ i => rw [hsucc]; exact B.ordered (Fin.succ_lt_succ_iff.mp hij)
  refine ⟨⟨r, -1, hm, ?_, ?_, ?_⟩, by change (r 0).coordinate = 0; rw [hr, hz], he, rfl⟩
  · intro i
    cases i using Fin.cases with
    | zero => norm_num [hr, hn]
    | succ i =>
      rw [hsucc]
      have hpow : (-1 : ℝ) ^ (8 - i.succ.val) = -((-1 : ℝ) ^ i.val) := by
        fin_cases i <;> norm_num
      rw [hpow, neg_one_mul, neg_mul, neg_neg]
      exact B.alternating i
  · intro i hi
    cases i using Fin.cases with
    | zero => rw [hr]; exact hn
    | succ i =>
      rw [hsucc] at hi
      exact ((B.inside i).1.ne' hi).elim
  · intro i hi
    have hu : (r i).coordinate < 1 := lt_of_le_of_lt (hm.monotone (Fin.le_last i)) he
    exact (hu.ne hi).elim

/-- Append a positive infinite row after the eight interior rows. -/
theorem InteriorEight.appendOne (B : InteriorEight K b) (z : PhysicalContactRow K b)
    (hz : z.coordinate = 1) (hp : 0 < z.factor) :
    ∃ R : NineRows K b, 0 < (R.row 0).coordinate ∧ (R.row 8).coordinate = 1 ∧
      R.orientation = 1 := by
  let r : Fin 9 → PhysicalContactRow K b := Fin.snoc B.row z
  have hr : r 8 = z := Fin.snoc_last _ _
  have hc (i : Fin 8) : r i.castSucc = B.row i := Fin.snoc_castSucc _ _ _
  have he : 0 < (r 0).coordinate := by
    rw [show (0 : Fin 9) = (0 : Fin 8).castSucc by decide, hc]
    exact (B.inside 0).1
  have hm : StrictMono (fun i ↦ (r i).coordinate) := by
    intro i j hij
    change (r i).coordinate < (r j).coordinate
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
    | cast i =>
      rw [hc]
      cases j using Fin.lastCases with
      | last =>
        change _ < (r 8).coordinate
        rw [hr, hz]
        exact (B.inside i).2
      | cast j => rw [hc]; exact B.ordered (Fin.castSucc_lt_castSucc_iff.mp hij)
  refine ⟨⟨r, 1, hm, ?_, ?_, ?_⟩, he, ?_, rfl⟩
  · intro i
    cases i using Fin.lastCases with
    | last =>
      change 0 < 1 * ((-1 : ℝ) ^ (8 - 8) * (r 8).factor)
      norm_num [hr, hp]
    | cast i =>
      rw [hc, one_mul]
      have hpow : (-1 : ℝ) ^ (8 - i.castSucc.val) = (-1 : ℝ) ^ i.val := by
        fin_cases i <;> norm_num
      rw [hpow]
      exact B.alternating i
  · intro i hi
    have hu : 0 < (r i).coordinate := he.trans_le (hm.monotone (Fin.zero_le i))
    exact (hu.ne' hi).elim
  · intro i hi
    cases i using Fin.lastCases with
    | last => change 0 < (r 8).factor; rw [hr]; exact hp
    | cast i =>
      rw [hc] at hi
      exact ((B.inside i).2.ne hi).elim
  · change (r 8).coordinate = 1
    rw [hr, hz]

/-- Zero takes precedence in the double-degenerate case. With neither
weak end active the given support already has nine finite positive nodes. -/
def NineRows.Canonical (R : NineRows K b) : Prop :=
  ((R.row 0).coordinate = 0 ↔ b.coeff 0 = 0) ∧
    ((R.row 8).coordinate = 1 ↔ b.coeff 0 ≠ 0 ∧ b.coeff 8 = 0)

/-- Select a canonical support in the original box, using exactly the same
weak reference. Both active endpoints remain constraints on that reference. -/
theorem exists_canonical_contactRows (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) :
    ∃ R : NineRows K (numeratorPoly D.weak), R.Canonical := by
  obtain ⟨R⟩ := exists_nineRows hs hf D
  obtain ⟨B⟩ := R.interiorEight
  obtain ⟨h₇, h₁⟩ := weakReference_coeff_seven_one_pos hs hf D
  by_cases hz : (numeratorPoly D.weak).coeff 0 = 0
  · obtain ⟨S, hs₀, hs₁, _⟩ :=
      B.prependZero (physicalZeroRow hs hz h₁) rfl (physicalZeroRow_factor_neg hs hz h₁)
    exact ⟨S, ⟨iff_of_true hs₀ hz, iff_of_false hs₁.ne (fun h ↦ h.1 hz)⟩⟩
  by_cases ho : (numeratorPoly D.weak).coeff 8 = 0
  · let z := physicalOneRow K (natDegree_numeratorPoly_le _) ho h₇
    have hp : 0 < z.factor := one_div_pos.mpr h₇
    obtain ⟨S, hs₀, hs₁, _⟩ := B.appendOne z rfl hp
    exact ⟨S, ⟨iff_of_false hs₀.ne' hz, iff_of_true hs₁ ⟨hz, ho⟩⟩⟩
  exact ⟨R, ⟨iff_of_false (fun h ↦ hz ((R.row 0).reference_coeff_zero hs h)) hz,
    iff_of_false (fun h ↦ ho ((R.row 8).reference_coeff_eight h)) (fun h ↦ ho h.2)⟩⟩

/-- A counterexample to the unrestricted octic problem would yield a stable
failed box, one weak numerator and nine increasing, positively dependent
rows with the indicated canonical endpoint convention. -/
theorem firstLoss_canonical (hf : ¬ RobustSPRStatement) :
    ∃ K : Box 8, K.Stable ∧ ¬ K.HasSPR ∧
      ∃ (D : K.ContactCertificate) (R : NineRows K (numeratorPoly D.weak)),
        R.Canonical ∧ ∃ w : Fin 9 → ℝ, (∀ i, 0 < w i) ∧
          ∑ i, w i • compactRow (n := 8) (R.row i).denominator (R.row i).coordinate = 0 := by
  obtain ⟨K, hs, hk, ⟨D⟩⟩ := firstLoss hf
  obtain ⟨R, hr⟩ := exists_canonical_contactRows hs hk D
  exact ⟨K, hs, hk, D, R, hr, R.positive_weights⟩

end

end SPR.N8
