import SPR.General.Constant.Zero
import SPR.General.ContactAxes

/-!
# One origin margin for every order and arbitrary bounds on later coefficients
-/

namespace SPR.General.Constant

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- A normalized candidate with a small constant fails a physical test. -/
theorem margin (h : Rejects K m zero) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ stdSimplex ℝ (Fin (m + 1)),
      r < (numeratorPoly x).coeff 0 ∨
        ∃ a, K.Contains a ∧ ∃ w : ℝ, Segment.pairing a (numeratorPoly x) w < 0 := by
  let P (y : ℝ × RowSpace m) :=
    y.1 < (numeratorPoly y.2).coeff 0 ∨
      ∃ a, K.Contains a ∧ ∃ w : ℝ, Segment.pairing a (numeratorPoly y.2) w < 0
  have ho : IsOpen {y | P y} := by
    change IsOpen ({y : ℝ × RowSpace m | y.1 < (numeratorPoly y.2).coeff 0} ∪
      {y | ∃ a, K.Contains a ∧ ∃ w : ℝ, Segment.pairing a (numeratorPoly y.2) w < 0})
    refine IsOpen.union
      (isOpen_lt continuous_fst ((RawBox.continuous_coeff 0).comp continuous_snd)) ?_
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨a,ha,w,hw⟩
    let f (x : ℝ × RowSpace m) := Segment.pairing a (numeratorPoly x.2) w
    have hc : Continuous f := by
      have hu := (Pole.evaluation_continuous (n := m) (axis w)).comp (continuous_snd (X := ℝ))
      exact Complex.continuous_re.comp (hu.mul continuous_const)
    apply Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds
      (show f y < 0 from hw))
    exact fun _ hh ↦ ⟨a,ha,w,hh⟩
  have he := isOpen_universal_compact (p := P)
    (isCompact_stdSimplex ℝ (Fin (m + 1))) ho
  have hz : ∀ x ∈ stdSimplex ℝ (Fin (m + 1)), P (0,x) := by
    intro x hx
    rcases (Pole.polynomial_nonneg hx 0).eq_or_lt with hr | hr
    · exact Or.inr (h _ (Pole.polynomial_ne hx) (natDegree_numeratorPoly_le x)
        (Pole.polynomial_nonneg hx) hr.symm)
    exact Or.inl hr
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp he 0 hz
  exact ⟨ε / 2,half_pos hε,hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε)⟩

/-- A closed condition detecting the violation of any one coefficient bound.
An index above the actual degree can only contribute when the constant
is nonpositive. -/
def exceeds (u : ℕ → ℝ) (hu : ∀ j, 0 < u j) : Restriction where
  test b := b.coeff 0 ≤ 0 ∨ ∃ j, u j * b.coeff 0 ≤ b.coeff j
  scale b h c hc := by
    simp only [coeff_C_mul]
    rcases h with he | ⟨j,hj⟩
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hc.le he)
    exact Or.inr ⟨j,by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hj hc.le⟩
  closed m := by
    have he :
        {x : RowSpace m | (numeratorPoly x).coeff 0 ≤ 0 ∨
          ∃ j, u j * (numeratorPoly x).coeff 0 ≤ (numeratorPoly x).coeff j} =
        {x | (numeratorPoly x).coeff 0 ≤ 0} ∪ ⋃ j : Fin (m + 1),
          {x | u j * (numeratorPoly x).coeff 0 ≤ (numeratorPoly x).coeff j} := by
      ext x
      simp only [mem_setOf_eq,mem_union,mem_iUnion]
      constructor
      · rintro (h | ⟨j,hj⟩)
        · exact Or.inl h
        by_cases ht : j < m + 1
        · exact Or.inr ⟨⟨j,ht⟩,hj⟩
        left
        rw [coeff_eq_zero_of_natDegree_lt ((natDegree_numeratorPoly_le _).trans_lt
          (by omega : m < j))] at hj
        exact nonpos_of_mul_nonpos_right hj (hu j)
      rintro (h | ⟨j,hj⟩)
      · exact Or.inl h
      exact Or.inr ⟨j,hj⟩
    rw [he]
    exact (isClosed_le (RawBox.continuous_coeff 0) continuous_const).union
      (isClosed_iUnion_of_finite fun i ↦ isClosed_le
        (continuous_const.mul (RawBox.continuous_coeff 0)) (RawBox.continuous_coeff _))

/-- Upper bounds for the higher coefficients can be arbitrarily small,
even if they have been prescribed before producing any of the extensions. -/
theorem impose (h : Rejects K m zero) :
    ∃ R : ℝ, ∃ hr : 0 < R, ∀ u : ℕ → ℝ, ∀ hu : ∀ j, 0 < u j, Rejects K m
      (exceeds (fun j ↦ if j ≤ m then R else u j)
        (fun j ↦ by split <;> first | exact hr | exact hu j)) := by
  obtain ⟨r,hr,hb⟩ := margin h
  refine ⟨r⁻¹,inv_pos.mpr hr,fun u hu b hn hd hp hx ↦ ?_⟩
  obtain ⟨x,hx',c,hc,he⟩ := Pole.compact_vectors hn hd hp
  rcases hb x hx' with h₀ | ⟨a,ha,w,hw⟩
  · rw [he,coeff_C_mul] at h₀
    have ht : 0 < b.coeff 0 := pos_of_mul_pos_right (hr.trans h₀) hc.le
    rcases hx with hf | ⟨j,hj⟩
    · exact (hf.not_gt ht).elim
    exfalso
    dsimp only at hj
    by_cases h : j ≤ m
    · rw [if_pos h] at hj
      have h₁ : b.coeff 0 ≤ r * b.coeff j := (inv_mul_le_iff₀ hr).mp hj
      have h₂ : c * b.coeff j ≤ 1 := by
        have hj' : x ⟨j,by omega⟩ ≤ 1 := by
          rw [← hx'.2]
          exact Finset.single_le_sum (fun i _ ↦ hx'.1 i) (Finset.mem_univ _)
        have he' := coeff_numeratorPoly x ⟨j,by omega⟩
        rw [he,coeff_C_mul] at he'
        exact he'.trans_le hj'
      exact h₀.not_ge (calc
        c * b.coeff 0 ≤ c * (r * b.coeff j) := mul_le_mul_of_nonneg_left h₁ hc.le
        _ = r * (c * b.coeff j) := mul_left_comm _ _ _
        _ ≤ r := mul_le_of_le_one_right hr.le h₂)
    rw [if_neg h,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge h))] at hj
    exact hj.not_gt (mul_pos (hu _) ht)
  refine ⟨a,ha,w,?_⟩
  have hmul : Segment.pairing a (C c * b) w = c * Segment.pairing a b w := by
    simp [Segment.pairing,Segment.value,Complex.mul_re,Complex.mul_im]
    ring
  rw [he,hmul] at hw
  exact neg_of_mul_neg_right hw hc.le

theorem bounds {u : ℕ → ℝ} {hu : ∀ j, 0 < u j}
    (h : Rejects K (n + 1) (exceeds u hu)) (hs : K.Stable)
    (hb : b ≠ 0) (hd : b.natDegree ≤ n)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) :
    0 < b.coeff 0 ∧ ∀ i, b.coeff i < u i * b.coeff 0 := by
  have hf (a) (ha : K.Contains a) := pairing_nonneg (hs _ ha) (hw _ ha)
  have hn : ¬ (exceeds u hu).test b := by
    intro hx
    obtain ⟨a,ha,w,ht⟩ := h b hb (hd.trans (Nat.le_succ _))
      (Witness.weak_coefficients hs hd hf) hx
    exact ht.not_ge (hf _ ha w)
  exact ⟨lt_of_not_ge (fun he ↦ hn (Or.inl he)),fun i ↦
    lt_of_not_ge (fun he ↦ hn (Or.inr ⟨i,he⟩))⟩

end
end SPR.General.Constant
