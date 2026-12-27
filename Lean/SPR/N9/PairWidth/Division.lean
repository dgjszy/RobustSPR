import SPR.N9.PairJet.Test

/-!
# Division at a nonnegative argument preserves ordinary coefficients
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

def PositiveCoeffs (E : ℝ[X]) : Prop := ∀ i, 0 ≤ E.coeff i

namespace PositiveCoeffs
variable {E : ℝ[X]} (h : PositiveCoeffs E)
include h

theorem eval {x : ℝ} (hx : 0 ≤ x) : 0 ≤ E.eval x := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (h i) (pow_nonneg hx _))

theorem split {x : ℝ} (hx : 0 ≤ x) :
    ∃ T : ℝ[X], E = C (E.eval x) + T * (X-C x) ∧ PositiveCoeffs T ∧
      ∀ n, E.natDegree ≤ n+1 → T.natDegree ≤ n := by
  have hr : (E-C (E.eval x)).IsRoot x := by rw [IsRoot.def,eval_sub,eval_C,sub_self]
  obtain ⟨T,ht⟩ := dvd_iff_isRoot.mpr hr
  rw [mul_comm] at ht
  refine ⟨T,?_,?_,?_⟩
  · rw [← ht]; ring
  · have he (i : ℕ) : E.coeff (i+1) = T.coeff i - T.coeff (i+1)*x := by
      have hf := congrArg (fun p : ℝ[X] => p.coeff (i+1)) ht
      simpa only [coeff_sub,coeff_C_succ,sub_zero,coeff_mul_X_sub_C] using hf
    intro i
    suffices ∀ k l : ℕ, T.natDegree < l+k → 0 ≤ T.coeff l from
      this (T.natDegree+1) i (by omega)
    intro k
    induction k with
    | zero =>
      intro l hl
      rw [Nat.add_zero] at hl
      rw [coeff_eq_zero_of_natDegree_lt hl]
    | succ k ih =>
      intro l hl
      have hn := ih (l+1) (by omega)
      linarith only [he l,h (l+1),mul_nonneg hn hx]
  · intro n hn
    by_cases hz : T = 0
    · simp [hz]
    have hd := (natDegree_sub_le E (C (E.eval x))).trans
      (max_le hn (by simp))
    rw [ht,natDegree_mul hz (X_sub_C_ne_zero _),natDegree_X_sub_C] at hd
    omega
end PositiveCoeffs

end
end SPR.N9.PairWidth
