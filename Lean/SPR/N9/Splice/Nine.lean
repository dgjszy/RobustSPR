import SPR.N9.Limit.Weights

/-!
# Nine alternating signs force all nine readings to vanish
-/
namespace SPR.N9.Splice
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

/-- A seventh-degree polynomial cannot have nine weak alternating values with
one strict value. The normalization chosen here starts with a positive sign. -/
theorem nine {p : ℝ[X]} {z : Fin 9 → ℝ} (hm : StrictMono z) (hd : p.natDegree ≤ 7)
    (hn : ∀ i, 0 ≤ (-1 : ℝ) ^ i.val * p.eval (z i)) (j : Fin 9) :
    p.eval (z j) = 0 := by
  have hs := sum_eval_div_nodeDenominator hm.injective hd
  have hp (i : Fin 9) : 0 ≤ p.eval (z i) / nodeDenominator z i := by
    have h := signed_nodeDenominator_pos hm i
    have he : (-1 : ℝ) ^ (9 - 1 - i.val) = (-1 : ℝ) ^ i.val := by
      fin_cases i <;> norm_num
    rw [he] at h
    have hnz : (-1 : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [← mul_div_mul_left _ _ hnz]
    exact div_nonneg (hn i) h.le
  have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hp i)).mp hs j (Finset.mem_univ j)
  exact (div_eq_zero_iff.mp hv).resolve_right (nodeDenominator_ne_zero hm.injective j)

/-- Remove a factor of known sign, including at a weak inequality. -/
theorem unsign {s a v : ℝ} (hs : 0 < s * a) (h : 0 ≤ a * v) : 0 ≤ s * v := by
  apply nonneg_of_mul_nonneg_right _ hs
  rw [mul_mul_mul_comm]
  exact mul_nonneg (mul_self_nonneg _) h

end
end SPR.N9.Splice
