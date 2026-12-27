import SPR.N9.FourValues.Basis

/-!
# The divided difference of a proper quotient

Interpolate the numerator once in the omitted-factor basis. This gives
a diagonal expression for the kernel without reducing the quotient or
using any unproved assertion about its residues.
-/
namespace SPR.N9.FourValues
noncomputable section
open Polynomial Finset SPR.General.RadiusBound

variable {n : ℕ} (z : Fin n → ℝ) (V : ℝ[X])

def weight (i : Fin n) := V.eval (z i) / (nodeOmit z i).eval (z i)

theorem numerator (hz : Function.Injective z) (hv : V.natDegree < n) :
    V = ∑ i, C (weight z V i) * nodeOmit z i := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hz.injOn
  · rw [card_univ,Fintype.card_fin]
    exact (degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr hv)
  · rw [card_univ,Fintype.card_fin]
    have hd : (∑ i, C (weight z V i) * nodeOmit z i).natDegree ≤ n-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (omit_degree z i))
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hv
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (hd.trans_lt (Nat.sub_lt hn one_pos)))
  intro i _
  rw [eval_finsetSum,Finset.sum_eq_single i]
  · rw [eval_mul,eval_C,weight,div_mul_cancel₀ _ (nodeOmit_eval_ne_zero hz i)]
  · intro j _ hj
    rw [eval_mul,eval_nodeOmit_other hj,mul_zero]
  · simp

def kernel (t u : ℝ) :=
  ∑ i, weight z V i * (nodeOmit z i).eval t * (nodeOmit z i).eval u

theorem bezout (hz : Function.Injective z) (hv : V.natDegree < n) (t u : ℝ) :
    V.eval t*(nodeProduct z).eval u - V.eval u*(nodeProduct z).eval t =
    (u-t)*kernel z V t u := by
  have h (b : ℝ) : V.eval b = ∑ i, weight z V i * (nodeOmit z i).eval b := by
    conv => lhs; rw [numerator z V hz hv]
    simp only [eval_finsetSum,eval_mul,eval_C]
  rw [h t,h u,kernel,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← nodeOmit_factor z i]
  simp only [eval_mul,eval_sub,eval_X,eval_C]
  ring

theorem det_kernel (hz : Function.Injective z) (hw : ∀ i, 0 < weight z V i)
    {t u : Fin n → ℝ} (ht : StrictMono t) (hu : StrictMono u) :
    0 < (Matrix.of fun i j => kernel z V (t i) (u j)).det := by
  have he : (Matrix.of fun i j => kernel z V (t i) (u j)) =
      samples z t * Matrix.diagonal (weight z V) * (samples z u).transpose := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_apply,kernel]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal,Matrix.transpose_apply]
    unfold samples
    simp only [Matrix.of_apply]
    ring
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,mul_right_comm]
  exact mul_pos (pair z t hz ht hu) (Finset.prod_pos fun i _ => hw i)

end
end SPR.N9.FourValues
