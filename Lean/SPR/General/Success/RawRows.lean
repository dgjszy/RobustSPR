import SPR.General.Loss.Parity
import SPR.General.WideBoxes.Definitions

/-!
# Compact frequency tests without fixing the leader

The compactified pairing is continuous jointly in every source coefficient
and the squared-frequency coordinate. A weak direction and a correction
where it vanishes give a single strict polynomial of the required degree.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

variable {n : ℕ} (K : RawBox n)

/-- The compact set of physical rows, with the leading endpoint included. -/
noncomputable def rows : Set (RowSpace n) :=
  (fun x : RowSpace n × ℝ ↦ compactRow (n := n) (numeratorPoly x.1) x.2) ''
    (Icc K.lower K.upper ×ˢ Icc 0 1)

theorem continuous_coeff (i : ℕ) :
    Continuous (fun q : RowSpace n ↦ (numeratorPoly q).coeff i) := by
  by_cases hi : i < n + 1
  · have he (q : RowSpace n) : (numeratorPoly q).coeff i = q ⟨i, hi⟩ :=
      coeff_numeratorPoly q ⟨i, hi⟩
    simp only [he]
    exact continuous_apply _
  · have hz (q : RowSpace n) : (numeratorPoly q).coeff i = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_numeratorPoly_le q).trans_lt (by omega))
    simp only [hz]
    exact continuous_const

theorem continuous_row (n : ℕ) :
    Continuous (fun x : RowSpace n × ℝ ↦ compactRow (n := n) (numeratorPoly x.1) x.2) := by
  apply continuous_pi
  intro j
  simp only [compactRow, pairingCoeff_sum]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  have h : Continuous (fun x : RowSpace n × ℝ ↦
      ∑ i ∈ Finset.range (2*k+1), (-1 : ℝ)^(k+i) *
        (X ^ (j : ℕ) : ℝ[X]).coeff (2*k-i) * (numeratorPoly x.1).coeff i) := by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact continuous_const.mul ((continuous_coeff i).comp continuous_fst)
  exact (h.mul (continuous_snd.pow _)).mul ((continuous_const.sub continuous_snd).pow _)

theorem compact_rows : IsCompact K.rows :=
  (isCompact_Icc.prod isCompact_Icc).image (continuous_row n)

theorem row_mem {a : ℝ[X]} (ha : K.Contains a) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    compactRow (n := n) a u ∈ K.rows := by
  refine ⟨(fun j ↦ a.coeff j, u), ⟨⟨fun j ↦ (ha.2 j).1, fun j ↦ (ha.2 j).2⟩, hu⟩, ?_⟩
  simp only [numeratorPoly_eq_of_degree ha.1.le]

/-- Recover actual degree from the infinite row, and use all finite rows on the real axis. -/
theorem solution_of_rows (hs : K.Stable) (b : RowSpace n)
    (h : ∀ r ∈ K.rows, 0 < rowDot r b) :
    (numeratorPoly b).natDegree = n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (numeratorPoly b) w := by
  have ha := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl, K.ordered i⟩)
  have ht := h _ (K.row_mem ha (u := 1) ⟨zero_le_one, le_rfl⟩)
  rw [rowDot_compactRow_one ha.1.le] at ht
  have hbn : b (Fin.last n) ≠ 0 := left_ne_zero_of_mul ht.ne'
  refine ⟨polynomial_degree _ hbn, ?_⟩
  intro a hmem
  apply (Segment.frequencySPR_iff_pairing_pos (hs _ hmem)).mpr
  intro w
  have hp : 0 < 1 + w^2 := by positivity
  have hu : w^2 / (1+w^2) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩
  have hr := h _ (K.row_mem hmem hu)
  rw [rowDot_at_frequency hmem.1.le] at hr
  exact (div_pos_iff_of_pos_right (pow_pos hp n)).mp hr

/-- On the compact region where the correction can hurt, the weak part
is already positive and stays so for a uniformly small perturbation. -/
theorem correct_compact {R : Set (RowSpace n)} (hc : IsCompact R)
    (v d : RowSpace n) (h : ∀ r ∈ R,
    0 ≤ rowDot r v ∧ (rowDot r v = 0 → 0 < rowDot r d)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ R, 0 < rowDot r (v + ε • d) := by
  let B := R ∩ {r | rowDot r d ≤ 0}
  have hb : IsCompact B := hc.inter_right
    (isClosed_le (rowFunctional d).continuous_of_finiteDimensional continuous_const)
  have hop : IsOpen {e : ℝ | ∀ r ∈ B, 0 < rowDot r (v + e • d)} := by
    refine isOpen_universal_compact hb
      (p := fun x : ℝ × RowSpace n ↦ 0 < rowDot x.2 (v + x.1 • d)) ?_
    refine isOpen_lt continuous_const ?_
    simp only [rowDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have h0 : (0 : ℝ) ∈ {e : ℝ | ∀ r ∈ B, 0 < rowDot r (v + e • d)} := by
    intro r hr
    simp only [zero_smul, add_zero]
    exact (h r hr.1).1.lt_of_ne (fun he ↦ hr.2.not_gt ((h r hr.1).2 he.symm))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hop 0 h0
  have hr' : 0 < r/2 := by positivity
  refine ⟨r/2, hr', fun a ha ↦ ?_⟩
  rcases le_or_gt (rowDot a d) 0 with hle | hgt
  · exact hball (show r/2 ∈ Metric.ball (0 : ℝ) r by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr']
      exact half_lt_self hr) a ⟨ha, hle⟩
  · have he : rowDot a (v + (r/2) • d) = rowDot a v + r/2 * rowDot a d := by
      simp only [rowDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [he]
    exact add_pos_of_nonneg_of_pos (h a ha).1 (mul_pos hr' hgt)

/-- Specialize compact correction to every member of one raw box. -/
theorem correction (v d : RowSpace n) (h : ∀ r ∈ K.rows,
    0 ≤ rowDot r v ∧ (rowDot r v = 0 → 0 < rowDot r d)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ K.rows, 0 < rowDot r (v + ε • d) :=
  correct_compact K.compact_rows v d h

end SPR.General.WideBoxes.RawBox
