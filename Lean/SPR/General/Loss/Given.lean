import SPR.General.Loss.Alternation

/-!
# Keeping a prescribed weak solution

If the very box supporting a prescribed weak polynomial has no strict
solution, the alternation can be taken for that polynomial itself.
No contraction, normalization of the polynomial or change of coordinates
appears in the result.
-/

namespace SPR.General.Loss

open Polynomial Set

noncomputable section

variable {n : ℕ} {K : Box n} {b : ℝ[X]}

/-- The original finite-frequency condition implies compact nonnegativity. -/
theorem nonnegative_rows (hs : K.Stable) (hd : b.natDegree ≤ n)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) :
    ∀ r ∈ K.compactRows, 0 ≤ rowDot r (fun j ↦ b.coeff j) := by
  rintro _ ⟨⟨a,u⟩,⟨ha,hu⟩,rfl⟩
  have hm := K.contains_monicPoly a (fun j ↦ ⟨ha.1 j,ha.2 j⟩)
  have hp := hw _ hm
  rcases lt_or_eq_of_le hu.2 with hu' | rfl
  · obtain ⟨w,rfl⟩ := finite_compactification_surj hu.1 hu'
    rw [rowDot_polynomial hm hd]
    exact div_nonneg (pairing_nonneg (hs _ hm) hp w) (by positivity)
  · rw [rowDot_compactRow_one hm.2.1.le,coeff_top hm,mul_one]
    exact weak_top_nonneg hm.1 hm.2.1 hd (fun w _ ↦ hp w)

/-- Any weak numerator is tight on all selected contacts. -/
theorem Support.prescribed (D : K.ContactCertificate) (h : Reference K b) :
    Nonempty (Support D b) := by
  let c : RowSpace n := fun j ↦ b.coeff j
  let z (i : Fin D.count) := compactRow (n := n) (D.denominator i) (D.coordinate i)
  have hz (i : Fin D.count) : 0 ≤ rowDot (z i) c :=
    nonnegative_rows h.stable h.degree h.weak _ (K.compactRow_mem (D.member i) (D.coordinate_mem i))
  have he : ∑ i, D.weight i * rowDot (z i) c = 0 := by
    simpa only [z,map_sum,map_smul,smul_eq_mul,map_zero,rowFunctional_apply] using
      congrArg (rowFunctional c) D.zero_rows
  have hc (i : Fin D.count) : rowDot (z i) c = 0 := by
    have hm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (D.weight_pos j).le (hz j))).mp he i (Finset.mem_univ _)
    exact (mul_eq_zero.mp hm).resolve_left (D.weight_pos i).ne'
  choose r hr using fun i ↦ h.row (D.member i) (D.coordinate_mem i) (hc i)
  exact ⟨⟨h,r,fun i ↦ (hr i).1,fun i ↦ (hr i).2⟩⟩

/-- The normalization needed for Carathéodory does not change the subsequent reference. -/
theorem Reference.certificate (h : Reference K b) (hf : ¬ K.HasSPR) :
    Nonempty K.ContactCertificate := by
  let c : RowSpace n := fun j ↦ b.coeff j
  have hc : c ≠ 0 := by
    intro he
    have hh : numeratorPoly c = b := numeratorPoly_eq_of_degree h.degree
    apply h.ne
    rw [← hh,he]
    simp [numeratorPoly,WideBoxes.polynomial]
  have hp := norm_pos_iff.mpr hc
  have ht : 0 < ‖c‖⁻¹ := inv_pos.mpr hp
  have hm : ‖‖c‖⁻¹ • c‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le,inv_mul_cancel₀ hp.ne']
  apply K.exists_contactCertificate h.stable hf _ hm
  intro r hr
  have hh : 0 ≤ ‖c‖⁻¹ * rowDot r c :=
    mul_nonneg ht.le (nonnegative_rows h.stable h.degree h.weak _ hr)
  simpa only [rowDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm] using hh

/-- Same-box alternation for the given weak solution, without rescaling it. -/
theorem failure_iff_given_weak (hn : 3 ≤ n) (hs : K.Stable) (hb : b ≠ 0)
    (hd : b.natDegree ≤ n) (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) :
    ¬ K.HasSPR ↔ Reference K b ∧ Nonempty (Alternating K b) := by
  constructor
  · intro hf
    have h := Reference.of_failure hn hs hf hb hd hw
    obtain ⟨D⟩ := h.certificate hf
    obtain ⟨S⟩ := Support.prescribed D h
    obtain ⟨A,_⟩ := S.alternating
    exact ⟨h,⟨A⟩⟩
  · rintro ⟨h,⟨A⟩⟩
    exact A.failure h

end
end SPR.General.Loss

