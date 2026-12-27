import SPR.N9.RightPair.Ceiling

/-!
# One decreasing remainder for a physical quartic
-/
namespace SPR.N9.RightPair
noncomputable section

open Polynomial PairWidth SecPair

/-- After subtracting the monic term a translated simple pole pays the
whole cubic remainder, including its linearly adjusted top coefficient. -/
def residue (D : ℝ[X]) (K : ℝ) := D - X^3*(X-C K)

theorem residue_degree {D : ℝ[X]} {K : ℝ} (hd : D.natDegree ≤ 4) (ht : D.coeff 4 = 1) :
    (residue D K).natDegree ≤ 3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [residue,coeff_sub,mul_sub,coeff_sub,coeff_mul_C,← pow_succ]
  have h₃ : n ≠ 3 := by omega
  rw [coeff_X_pow,coeff_X_pow]
  by_cases h : n = 4
  · subst n
    simp [ht]
  rw [coeff_eq_zero_of_natDegree_lt (show D.natDegree < n by omega)]
  simp [h,h₃]

theorem residue_positive {D : ℝ[X]} {K : ℝ} (hc : PositiveCoeffs D)
    (ht : D.coeff 4 = 1) (hk : 0 < K) : PositiveCoeffs (residue D K) := by
  intro n
  rw [residue,coeff_sub,mul_sub,coeff_sub,coeff_mul_C,← pow_succ,coeff_X_pow,coeff_X_pow]
  by_cases h : n = 4
  · subst n
    norm_num [ht]
  simp only [h,if_false]
  split <;> linarith only [hc n,hk]

theorem residue_eval {D : ℝ[X]} {K : ℝ} (hc : PositiveCoeffs D)
    (ht : D.coeff 4 = 1) (hk : 0 < K) {x : ℝ} (hx : 0 < x) :
    0 < (residue D K).eval x := by
  have h := residue_positive hc ht hk
  have he : 0 < (residue D K).coeff 3 := by
    rw [residue,coeff_sub,mul_sub,coeff_sub,coeff_mul_C,← pow_succ]
    norm_num
    linarith only [hc 3,hk]
  have hn : 3 ≤ (residue D K).natDegree := le_natDegree_of_ne_zero he.ne'
  rw [eval_eq_sum_range]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (h i) (pow_pos hx _).le)
    ⟨3,Finset.mem_range.mpr (by omega),mul_pos he (pow_pos hx _)⟩

end
end SPR.N9.RightPair
