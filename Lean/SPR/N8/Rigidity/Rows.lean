import SPR.N8.ScalarContactMoments

/-!
# Rigidity on the original nine compact rows

For an arbitrary contact certificate of a stable failed octic box, a
test nonnegative just on its nine rows is proportional to its reference.
The determinant polynomial is recovered on the compact parameter before
returning to the ordinary axis. Either endpoint may be among the rows.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)

private theorem all_tight (v : RowSpace 8)
    (hv : ∀ i, 0 ≤ rowDot (compactRow (D.denominator i) (D.coordinate i)) v)
    (i : Fin D.count) : rowDot (compactRow (D.denominator i) (D.coordinate i)) v = 0 := by
  have h : ∑ j, D.weight j * rowDot (compactRow (D.denominator j) (D.coordinate j)) v = 0 := by
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero,rowFunctional_apply] using
      congrArg (rowFunctional v) D.zero_rows
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (D.weight_pos j).le (hv j))).mp h i (Finset.mem_univ _)
  exact (mul_eq_zero.mp hz).resolve_left (D.weight_pos i).ne'

include hs hf

private theorem det_zero (v : RowSpace 8)
    (hv : ∀ i, 0 ≤ rowDot (compactRow (D.denominator i) (D.coordinate i)) v) :
    contactDeterminant (numeratorPoly D.weak) (numeratorPoly v) = 0 := by
  let p := contactDeterminant (numeratorPoly D.weak) (numeratorPoly v)
  have hd : p.natDegree ≤ 7 := contactDeterminant_degree_le
    (natDegree_numeratorPoly_le _) (natDegree_numeratorPoly_le _)
  obtain ⟨S⟩ := exists_scalarContactData hs hf D
  have hc : compactScalarPolynomial 7 p = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (contact_coordinates_injective hs hf D) ?_ ?_
    · intro i
      have h := all_tight D v hv i
      rw [S.pairing] at h
      rw [eval_compactScalarPolynomial]
      exact (mul_eq_zero.mp h).resolve_left (S.nonzero i)
    · rw [Fintype.card_fin,contact_count_eq_nine hs hf D]
      exact (compactScalarPolynomial_degree_le 7 p).trans_lt (by decide)
  let x : Fin 8 → ℝ := fun i ↦ i.val
  have hx : Function.Injective x := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hx ?_ ?_
  · intro i
    have hp : 0 ≤ x i := Nat.cast_nonneg _
    have h := congrArg (eval (x i / (1+x i))) hc
    rw [eval_compactScalarPolynomial,compactScalarEval_at_physical hd hp,eval_zero] at h
    exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  · rw [Fintype.card_fin]
    exact hd.trans_lt (by decide)

private theorem det_kernel {f : ℝ[X]} (hd : f.natDegree ≤ 8)
    (he : contactDeterminant (numeratorPoly D.weak) f = 0) :
    ∃ c : ℝ, f = numeratorPoly D.weak * C c := by
  let b := numeratorPoly D.weak
  have hc : IsCoprime (evenAxis b) (oddAxis b) := by
    obtain ⟨e,d,h₁,h₂,h₃⟩ := weakReference_factor hs hf D
    exact isCoprime_axes_of_hurwitz_factor h₁ h₂ h₃
  have h₇ : (oddAxis b).coeff 3 ≠ 0 := by
    rw [coeff_oddAxis]
    exact mul_ne_zero (by norm_num) (weakReference_coeff_seven_one_pos hs hf D).1.ne'
  have hq : oddAxis b ≠ 0 := fun h ↦ h₇ (by simp [h])
  have hQ : (oddAxis b).natDegree = 3 :=
    (oddAxis_degree_le (natDegree_numeratorPoly_le _)).antisymm (le_natDegree_of_ne_zero h₇)
  have hh : evenAxis b * oddAxis f = oddAxis b * evenAxis f := sub_eq_zero.mp he
  obtain ⟨p,hp⟩ := hc.symm.dvd_of_dvd_mul_left
    (show oddAxis b ∣ evenAxis b * oddAxis f by rw [hh]; exact dvd_mul_right _ _)
  have hz : p.natDegree = 0 := by
    by_cases h : p = 0
    · simp [h]
    have hh' := oddAxis_degree_le hd
    rw [hp,natDegree_mul hq h,hQ] at hh'
    omega
  rw [eq_C_of_natDegree_eq_zero hz] at hp
  have hE : evenAxis f = evenAxis b * C (p.coeff 0) := by
    apply mul_left_cancel₀ hq
    rw [← hh,hp]
    ring
  refine ⟨p.coeff 0,?_⟩
  have ha := assemble_axes f
  rw [hE,hp] at ha
  change f = b * C (p.coeff 0)
  rw [← assemble_axes b,← ha]
  simp only [assemble,mul_comp,C_comp,map_mul,expand_C]
  ring

/-- Even an arbitrary test satisfying just the selected row inequalities lies
on the one-dimensional kernel. No positivity of the test elsewhere is required. -/
theorem rigid_rows {f : ℝ[X]} (hd : f.natDegree ≤ 8)
    (hw : ∀ i, 0 ≤ rowDot (compactRow (n := 8) (D.denominator i) (D.coordinate i))
      (fun j ↦ f.coeff j)) :
    ∃ c : ℝ, f = numeratorPoly D.weak * C c := by
  have h := det_zero hs hf D _ hw
  rw [numeratorPoly_eq_of_degree hd] at h
  exact det_kernel hs hf D hd h

end
end SPR.N8
