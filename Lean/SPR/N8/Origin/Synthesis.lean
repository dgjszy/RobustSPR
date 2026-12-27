import SPR.N8.Origin.Exclusion

/-!
# Strict synthesis on the original box from a weak zero at the origin

The given polynomial is converted to a unit weak row vector, including
the infinite endpoint. For a failed box its own vector may be put on
the contact certificate, since the whole positive dependence lies in
the kernel of every weak functional. Thus the exclusion of both charts
with offset one applies to the *given* polynomial.
-/

namespace SPR.N8

open Polynomial SPR.General

noncomputable section

variable {K : Box 8}

/-- Nonnegativity of the actual ratio passes to all compact rows. -/
theorem weak_rows (hs : K.Stable) {b : ℝ[X]} (hd : b.natDegree ≤ 8)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) :
    ∀ r ∈ K.compactRows, 0 ≤ rowDot r (fun j ↦ b.coeff j) := by
  let c : RowSpace 8 := fun j ↦ b.coeff j
  have hc : numeratorPoly c = b := numeratorPoly_eq_of_degree hd
  rintro _ ⟨⟨a,u⟩,⟨ha,hu⟩,rfl⟩
  have hm := K.contains_monicPoly a (fun j ↦ ⟨ha.1 j,ha.2 j⟩)
  have hp := hw _ hm
  rcases lt_or_eq_of_le hu.2 with hu' | rfl
  · obtain ⟨w,rfl⟩ := finite_compactification_surj hu.1 hu'
    rw [rowDot_at_frequency hm.2.1.le,hc]
    exact div_nonneg (pairing_nonneg (hs _ hm) hp w) (by positivity)
  · have ht : (monicPoly a).coeff 8 = 1 :=
      (congrArg (monicPoly a).coeff hm.2.1.symm).trans hm.1.leadingCoeff
    rw [rowDot_compactRow_one hm.2.1.le,ht,mul_one]
    exact weak_top_nonneg hm.1 hm.2.1 hd (fun w _ ↦ hp w)

/-- Use a specified normalized weak numerator, preserving both endpoint zeros. -/
theorem witness_of_unit_weak (hs : K.Stable) (hf : ¬ K.HasSPR) (c : RowSpace 8)
    (hc : ‖c‖ = 1) (hw : ∀ r ∈ K.compactRows, 0 ≤ rowDot r c) :
    ∃ W : Witness K, W.cert.weak = c := by
  obtain ⟨D⟩ := K.exists_contactCertificate hs hf c hc hw
  let z (i : Fin D.count) := compactRow (n := 8) (D.denominator i) (D.coordinate i)
  have hz (i : Fin D.count) : 0 ≤ rowDot (z i) c :=
    hw _ (K.compactRow_mem (D.member i) (D.coordinate_mem i))
  have he : ∑ i, D.weight i * rowDot (z i) c = 0 := by
    simpa only [z,map_sum,map_smul,smul_eq_mul,map_zero,rowFunctional_apply] using
      congrArg (rowFunctional c) D.zero_rows
  have he' (i : Fin D.count) : rowDot (z i) c = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (D.weight_pos j).le (hz j))).1 he i (Finset.mem_univ _)
    exact (mul_eq_zero.mp h).resolve_left (D.weight_pos i).ne'
  let C : K.ContactCertificate :=
    { D with weak := c, weak_norm := hc, weak_nonneg := hw, contact := he' }
  obtain ⟨T⟩ := exists_finiteContactWitness hs hf C
  obtain ⟨B⟩ := exists_referencePhase hs hf C
  obtain ⟨k,p,q,h,_⟩ := PhaseChart.exists_realization hs hf C T B
  exact ⟨⟨hs,hf,C,T,B,k,p,q,h⟩,rfl⟩

/-- Recover a real contact witness for any given common nonzero weak polynomial
on a failed stable box, up to positive scale. -/
theorem witness_of_weak (hs : K.Stable) (hf : ¬ K.HasSPR) {b : ℝ[X]}
    (hn : b ≠ 0) (hd : b.natDegree ≤ 8)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) :
    ∃ W : Witness K, ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 9, W.cert.weak j = t * b.coeff j := by
  let c : RowSpace 8 := fun j ↦ b.coeff j
  have hc : c ≠ 0 := by
    intro he
    have hh : numeratorPoly c = b := numeratorPoly_eq_of_degree hd
    apply hn
    rw [← hh,he]
    simp [numeratorPoly,WideBoxes.polynomial]
  have hp := norm_pos_iff.mpr hc
  have ht : 0 < ‖c‖⁻¹ := inv_pos.mpr hp
  have hm : ‖‖c‖⁻¹ • c‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le,inv_mul_cancel₀ hp.ne']
  have hh (r) (hr : r ∈ K.compactRows) : 0 ≤ rowDot r (‖c‖⁻¹ • c) := by
    have h : 0 ≤ ‖c‖⁻¹ * rowDot r c := mul_nonneg ht.le (weak_rows hs hd hw _ hr)
    simpa only [rowDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm] using h
  obtain ⟨W,hW⟩ := witness_of_unit_weak hs hf _ hm hh
  exact ⟨W,_,ht,fun j ↦ by rw [hW]; rfl⟩

/-- Same-box strictification at a weak zero, for every stable octic box. -/
theorem hasSPR_of_weak_zero (hs : K.Stable) {b : ℝ[X]} (hn : b ≠ 0)
    (hd : b.natDegree ≤ 8) (hz : b.coeff 0 = 0)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) : K.HasSPR := by
  by_contra hf
  obtain ⟨W,t,_,he⟩ := witness_of_weak hs hf hn hd hw
  have h : (numeratorPoly W.cert.weak).coeff 0 = 0 := by
    have hh := coeff_numeratorPoly W.cert.weak 0
    exact hh.trans ((he 0).trans (by simpa using congrArg (t * ·) hz))
  have hh := W.offset_zero
  rw [W.actual.left,if_pos h] at hh
  contradiction

end
end SPR.N8
