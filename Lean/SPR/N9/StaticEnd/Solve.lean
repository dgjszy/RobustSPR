import SPR.N9.StaticEnd.Principal

/-!
# Determinants computed from the ten physical readings alone

The leading minor and its four column replacements specify a candidate
up to the overall sign. The only equality left is the last moment.
-/
namespace SPR.N9.StaticEnd.Grid
noncomputable section
open Polynomial Matrix
variable (L : Grid)

def block : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => L.entry (i.val + j.val)
def column (i : Fin 4) := L.entry (i.val + 4)
def lowVector (p : ℝ[X]) (j : Fin 4) := p.coeff j.val

def cubic (v : Fin 4 → ℝ) : ℝ[X] := ∑ j, C (v j) * X ^ j.val

theorem cubic_deg (v : Fin 4 → ℝ) : (cubic v).natDegree ≤ 3 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

theorem cubic_vec (v : Fin 4 → ℝ) : lowVector (cubic v) = v := by
  ext j
  simp [lowVector, cubic, finsetSum_coeff, Fin.val_inj]

theorem linear_rows {p : ℝ[X]} (hp : p.natDegree ≤ 4) :
    L.firstFour p ↔ L.block *ᵥ lowVector p = -(p.coeff 4 • L.column) := by
  have h (i : Fin 4) : L.form p (X ^ i.val) =
      (L.block *ᵥ lowVector p) i + p.coeff 4 * L.column i := by
    rw [L.hankel hp, Finset.sum_range_succ, mul_comm (p.coeff 4),
      ← Fin.sum_univ_eq_sum_range]
    rfl
  constructor
  · intro hf
    ext i
    exact eq_neg_of_add_eq_zero_left ((h i).symm.trans (hf _ i.isLt))
  intro he k hk
  rw [h ⟨k,hk⟩, he]
  exact neg_add_cancel _

variable {L} {G : ℝ[X]}

theorem nonsingular (ht : L.test G) : L.block.det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h := cubic_deg v
  have hz : L.firstFour (cubic v) := by
    rw [L.linear_rows (h.trans (by decide)), cubic_vec, he,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h), zero_smul, neg_zero]
  apply hv
  rw [← cubic_vec v, ht.2.2.2.2 _ h hz]
  ext i
  simp [lowVector]

/-- The determinant times the monic solution of the four equations. -/
def candidate (L : Grid) : ℝ[X] :=
  C L.block.det * X ^ 4 - cubic (L.block.cramer L.column)

theorem candidate_deg (L : Grid) : L.candidate.natDegree ≤ 4 := by
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]))
    ((cubic_deg _).trans (by decide))

theorem candidate_top (L : Grid) : L.candidate.coeff 4 = L.block.det := by
  rw [candidate, coeff_sub, coeff_C_mul_X_pow, if_pos rfl,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (cubic_deg _)), sub_zero]

theorem candidate_rows (L : Grid) : L.firstFour L.candidate := by
  have he : lowVector L.candidate = -(L.block.cramer L.column) := by
    ext i
    have hc := congrFun (cubic_vec (L.block.cramer L.column)) i
    simp only [lowVector] at hc
    rw [Pi.neg_apply, lowVector, candidate, coeff_sub, coeff_C_mul_X_pow,
      if_neg (ne_of_lt i.isLt), hc, zero_sub]
  rw [L.linear_rows L.candidate_deg, he, mulVec_neg, mulVec_cramer, candidate_top]

theorem proportional (ht : L.test G) :
    C (G.coeff 4) * L.candidate = C L.block.det * G := by
  have hi : Function.Injective L.block.mulVec :=
    Matrix.mulVec_injective_of_isUnit
      ((L.block.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr (nonsingular ht)))
  have he : G.coeff 4 • lowVector L.candidate = L.block.det • lowVector G := by
    apply hi
    rw [mulVec_smul, mulVec_smul, (L.linear_rows L.candidate_deg).mp L.candidate_rows,
      (L.linear_rows ht.1.le).mp ht.2.1, L.candidate_top, smul_neg, smul_neg,
      smul_comm]
  ext k
  rw [coeff_C_mul, coeff_C_mul]
  rcases lt_trichotomy k 4 with hk|rfl|hk
  · exact congrFun he ⟨k,hk⟩
  · rw [candidate_top, mul_comm]
  rw [coeff_eq_zero_of_natDegree_lt (L.candidate_deg.trans_lt hk),
    coeff_eq_zero_of_natDegree_lt (ht.1.le.trans_lt hk), mul_zero, mul_zero]

theorem mass_mul (L : Grid) (a : ℝ) (p : ℝ[X]) (i : Fin 10) :
    L.mass (C a * p) i = a * L.mass p i := by
  rw [mass, mass, eval_mul, eval_C, mul_div_assoc]

theorem form_mul (L : Grid) (a : ℝ) (p q : ℝ[X]) :
    L.form (C a * p) q = a * L.form p q := by
  simp only [form, mass_mul, Finset.mul_sum, mul_assoc]

/-- A test involving only true box data, the orientation and the marked grid. -/
def detected (L : Grid) :=
  L.block.det ≠ 0 ∧ L.form L.candidate (X ^ 4) = 0 ∧
    ∀ i, 0 < L.mass L.candidate 0 * L.mass L.candidate i

set_option maxHeartbeats 800000 in
theorem detect (ht : L.test G) : L.detected := by
  have hg : G.coeff 4 ≠ 0 := by
    rw [← ht.1, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h; have hh := ht.1; simp [h] at hh)
  have he := proportional ht
  refine ⟨nonsingular ht,?_,?_⟩
  · exact (mul_eq_zero.mp (show G.coeff 4 * L.form L.candidate (X ^ 4) = 0 by
      rw [← form_mul, he, form_mul, (test_admits ht).2.2 4 le_rfl, mul_zero])).resolve_left hg
  intro i
  have hm (j : Fin 10) : G.coeff 4 * L.mass L.candidate j = L.block.det * L.mass G j := by
    rw [← mass_mul, he, mass_mul]
  apply pos_of_mul_pos_right _ (sq_nonneg (G.coeff 4))
  rw [sq, mul_mul_mul_comm, hm, hm, mul_mul_mul_comm, ← sq]
  exact mul_pos (sq_pos_of_ne_zero (nonsingular ht)) (mul_pos (ht.2.2.2.1 0) (ht.2.2.2.1 i))

theorem detected.admits (h : L.detected) :
    L.admits (C (L.mass L.candidate 0) * L.candidate) := by
  refine ⟨(natDegree_C_mul_le _ _).trans L.candidate_deg,?_,?_⟩
  · intro i
    rw [mass_mul]
    exact h.2.2 i
  intro k hk
  rw [form_mul]
  apply mul_eq_zero_of_right
  rcases hk.eq_or_lt with he|hl
  · exact he.symm ▸ h.2.1
  exact L.candidate_rows k hl

/-- There is no existentially quantified trial polynomial in this alternative. -/
theorem determinant_criterion :
    ¬ SPR.General.P 9 ↔ ∃ L : Grid, L.detected := by
  constructor
  · intro hf
    obtain ⟨L,G,h⟩ := exact_test.mp hf
    exact ⟨L,detect h⟩
  rintro ⟨L,h⟩
  exact hankel_criterion.mpr ⟨L,_,h.admits⟩

end
end SPR.N9.StaticEnd.Grid
