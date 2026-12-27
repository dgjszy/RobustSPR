import SPR.N9.TripleLine.Cancel

/-!
# The degree-three proper column

Interpolate the square of the three-node product divided by the weak
cubic at the four weak poles. The four summands of the leading coefficient
are strictly positive. This fixes the sign of the final slope.
-/
namespace SPR.N9.TripleLine
noncomputable section
open Polynomial SPR.General.RadiusBound Finset FourValues

variable (z : Fin 4 → ℝ) (a : Fin 3 → ℝ) (V : ℝ[X])

def charge (i : Fin 4) :=
  (nodeProduct a).eval (z i) ^ 2 / (V.eval (z i) * (nodeOmit z i).eval (z i))

def initial : ℝ[X] := ∑ i, C (charge z a V i) * nodeOmit z i

theorem charge_pos (hw : ∀ i, 0 < weight z V i)
    (ha : ∀ i, (nodeProduct a).eval (z i) ≠ 0) (i : Fin 4) : 0 < charge z a V i := by
  have hs := (div_pos_iff.mp (hw i))
  unfold charge
  refine div_pos (sq_pos_of_ne_zero (ha i)) ?_
  rcases hs with ⟨h,k⟩ | ⟨h,k⟩
  · exact mul_pos h k
  · exact mul_pos_of_neg_of_neg h k

theorem initial_deg : (initial z a V).natDegree ≤ 3 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (Nat.le_of_lt_succ (omit_degree z i))

theorem omitted_top (i : Fin 4) : (nodeOmit z i).coeff 3 = 1 := by
  have h : (nodeOmit z i).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hd : (nodeOmit z i).natDegree = 3 := by
    rw [nodeOmit,natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (z j))]
    simp
  have he := h.coeff_natDegree
  rw [hd] at he
  exact he

theorem initial_pos (hw : ∀ i, 0 < weight z V i)
    (ha : ∀ i, (nodeProduct a).eval (z i) ≠ 0) : 0 < (initial z a V).coeff 3 := by
  rw [initial,finsetSum_coeff]
  apply Finset.sum_pos _ univ_nonempty
  intro i _
  rw [coeff_C_mul,omitted_top,mul_one]
  exact charge_pos z a V hw ha i

theorem initial_eq (hz : Function.Injective z) (hw : ∀ i, 0 < weight z V i) :
    nodeProduct z ∣ nodeProduct a ^ 2 - initial z a V * V := by
  apply nodeProduct_dvd hz
  intro i
  have hv : V.eval (z i) ≠ 0 := by
    intro e
    have h := hw i
    rw [weight,e,zero_div] at h
    exact lt_irrefl _ h
  rw [eval_sub,eval_pow,eval_mul,initial,eval_finsetSum,Finset.sum_eq_single i]
  · rw [eval_mul,eval_C,charge,sub_eq_zero]
    field_simp [nodeOmit_eval_ne_zero hz i]
  · intro j _ hj
    rw [eval_mul,eval_nodeOmit_other hj,mul_zero]
  · simp

end
end SPR.N9.TripleLine
