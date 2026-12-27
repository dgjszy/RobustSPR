import SPR.N8.FullBounds

/-!
# The scalar moment at the translated origin

For a positive-first interior support all nine physical masses are positive.
After multiplication by their respective heights the masses annihilate
every polynomial of degree at most eight vanishing at zero. The polynomial
with the last eight nodes as roots fixes the remaining sign.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} {b : ℝ[X]} {T : FiniteContactWitness K b}

/-- Original squared-frequency coordinate. -/
def FiniteContactWitness.node (T : FiniteContactWitness K b) (i : Fin 9) : ℝ :=
  (T.frequency i)^2

namespace PhaseChart.Matches

variable (h : PhaseChart.Matches .positive T)

include h

theorem all_indices : finiteContactIndices b = Finset.univ := by
  simp [finiteContactIndices, h.regular.1, h.regular.2]

theorem all_mem (i : Fin 9) : i ∈ finiteContactIndices b := by
  rw [h.all_indices]
  exact Finset.mem_univ i

theorem physical_pos (i : Fin 9) :
    0 < T.node i ∧ 0 < T.weight i := by
  have hh := T.physical i (h.all_mem i)
  exact ⟨sq_pos_of_pos hh.1, hh.2.1⟩

theorem node_mono : StrictMono T.node :=
  fun i j hij ↦ T.ordered i (h.all_mem i) j (h.all_mem j) hij

theorem head_pos : 0 < T.height 0 := by
  exact (h.up_iff ⟨0, by decide⟩).mp (by decide)

/-- The original nine columns are sufficient for every proper polynomial. -/
theorem physical_moment (f : ℝ[X]) (hd : f.natDegree ≤ 8) :
    ∑ i, T.weight i * Segment.pairing (T.denominator i) f (T.frequency i) = 0 := by
  have hz := le_antisymm (le_of_not_gt fun hh ↦ h.regular.1 (T.zeroMass_pos.mp hh))
    T.zeroMass_nonneg
  have ht := le_antisymm (le_of_not_gt fun hh ↦ h.regular.2 (T.topMass_pos.mp hh).2)
    T.topMass_nonneg
  have hm := T.moment (fun i ↦ f.coeff i)
  simpa only [h.all_indices, numeratorPoly_eq_of_degree hd, hz, ht, neg_zero, zero_mul,
    sub_zero] using hm

end PhaseChart.Matches

namespace PhaseChart.Realizes

variable (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  {T : FiniteContactWitness K (numeratorPoly D.weak)} {B : ReferencePhase (numeratorPoly D.weak)}
  {p q : ℕ} (h : PhaseChart.Realizes T B .positive p q)

include hs hf h

/-- The seven-degree determinant surjection makes all eight vanishing
moments available on this particular physical support. -/
theorem scalar_zero {P : ℝ[X]} (hd : P.natDegree ≤ 8) (hz : P.eval 0 = 0) :
    ∑ i, T.weight i * (T.height i * P.eval (T.node i)) = 0 := by
  have hd' : P.divX.natDegree ≤ 7 := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  obtain ⟨f, hfd, hfD⟩ := exists_weakReference_contactDeterminant_eq hs hf D hd'
  have hp := X_mul_divX_add P
  rw [coeff_zero_eq_eval_zero, hz, C_0, add_zero] at hp
  rw [← h.physical_moment f hfd]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨_, _, _, he, ho⟩ := T.corner_axes hs hf D (h.all_mem i)
  have hpair := pairing_of_contact_height (f := f) he ho
  change Segment.pairing _ f _ = T.node i * T.height i *
    (contactDeterminant (numeratorPoly D.weak) f).eval (T.node i) at hpair
  rw [hpair, hfD, ← mul_assoc (T.weight i)]
  have heval := congrArg (eval (T.node i)) hp
  rw [eval_mul, eval_X] at heval
  rw [← heval]
  ring

/-- The remaining scalar moment evaluates positively on polynomials with
positive constant, without a prescribed normalization of the masses. -/
theorem scalar_pos {P : ℝ[X]} (hd : P.natDegree ≤ 8) (hP : 0 < P.eval 0) :
    0 < ∑ i, T.weight i * (T.height i * P.eval (T.node i)) := by
  let Z := ∏ i : Fin 8, (C (T.node i.succ) - X)
  have hdZ : Z.natDegree ≤ 8 := by
    apply (natDegree_prod_le ..).trans
    have hle (i : Fin 8) (_ : i ∈ Finset.univ) :
        (C (T.node i.succ) - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    simpa using Finset.sum_le_sum hle
  have hZ (t : ℝ) (ht : t ≤ T.node 0) : 0 < Z.eval t := by
    rw [show Z = ∏ i : Fin 8, (C (T.node i.succ) - X) from rfl, eval_prod]
    apply Finset.prod_pos
    intro i _
    rw [eval_sub, eval_C, eval_X]
    exact sub_pos.mpr (ht.trans_lt (h.node_mono (Fin.succ_pos i)))
  have hZ₀ := hZ 0 (h.physical_pos 0).1.le
  let r := P.eval 0 / Z.eval 0
  have hr : 0 < r := div_pos hP hZ₀
  have hdiff : (P - C r * Z).natDegree ≤ 8 :=
    (natDegree_sub_le _ _).trans (max_le hd ((natDegree_C_mul_le ..).trans hdZ))
  have hz : (P - C r * Z).eval 0 = 0 := by
    rw [eval_sub, eval_mul, eval_C, show r = P.eval 0 / Z.eval 0 from rfl,
      div_mul_cancel₀ _ hZ₀.ne', sub_self]
  have hm := h.scalar_zero hs hf D hdiff hz
  simp only [eval_sub, eval_C_mul, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hm
  rw [hm, Finset.sum_eq_single 0]
  · exact mul_pos (h.physical_pos 0).2 (mul_pos h.head_pos (mul_pos hr (hZ _ le_rfl)))
  · intro i _ hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ i =>
      have hroot : Z.eval (T.node i.succ) = 0 := by
        dsimp only [Z]
        rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [hroot, mul_zero, mul_zero, mul_zero]
  · simp

end PhaseChart.Realizes
end
end SPR.N8
