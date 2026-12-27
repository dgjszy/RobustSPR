import SPR.General.RadiusBound.PartialFractions

/-!
# Collocation of the omitted-factor basis

No determinant of order four is expanded. Its sign is obtained by evaluating
the same coefficient matrix first on the roots, then at the contacts.
-/
namespace SPR.N9.FourValues
noncomputable section
open Polynomial Finset SPR.General.RadiusBound

variable {n : ℕ} (z v : Fin n → ℝ)

def samples : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (nodeOmit z j).eval (v i)
def coefficients : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (nodeOmit z j).coeff i

theorem omit_degree (j : Fin n) : (nodeOmit z j).natDegree < n := by
  rw [nodeOmit,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (z i))]
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one]
  simpa using card_erase_lt_of_mem (mem_univ j)

/-- Factor the sampling matrix without any zero-padding assumptions on the columns. -/
theorem factor_samples : samples z v = Matrix.vandermonde v * coefficients z := by
  ext i j
  simp only [samples,coefficients,Matrix.mul_apply,Matrix.of_apply,Matrix.vandermonde_apply]
  have h := supp_subset_range (omit_degree z j)
  rw [eval,eval₂,Polynomial.sum_eq_of_subset _ (fun k => zero_mul ((v i)^k)) h,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [RingHom.id_apply,mul_comm]

theorem at_nodes :
    samples z z = Matrix.diagonal (fun i => (nodeOmit z i).eval (z i)) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp only [samples,Matrix.of_apply,Matrix.diagonal_apply_eq]
  simp only [samples,Matrix.of_apply,Matrix.diagonal_apply_ne _ he,eval_nodeOmit_other (Ne.symm he)]

theorem nonzero (hz : Function.Injective z) : (coefficients z).det ≠ 0 := by
  have he : (samples z z).det ≠ 0 := by
    rw [at_nodes,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => nodeOmit_eval_ne_zero hz i
  rw [factor_samples,Matrix.det_mul] at he
  exact right_ne_zero_of_mul he

theorem oriented (h : StrictMono v) : 0 < (Matrix.vandermonde v).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hj =>
    sub_pos.mpr (h (Finset.mem_Ioi.mp hj))

/-- Any two increasing tuples give the same orientation. -/
theorem pair {u : Fin n → ℝ} (hz : Function.Injective z) (hv : StrictMono v)
    (hu : StrictMono u) : 0 < (samples z v).det * (samples z u).det := by
  rw [factor_samples,factor_samples,Matrix.det_mul,Matrix.det_mul,mul_mul_mul_comm]
  exact mul_pos (mul_pos (oriented v hv) (oriented u hu)) (mul_self_pos.mpr (nonzero z hz))

end
end SPR.N9.FourValues
