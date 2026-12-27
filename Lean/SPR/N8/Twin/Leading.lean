import SPR.N8.Twin.Parameters

/-!
# Two leading coefficients of products with possibly vanishing top term

The index n denotes the next-to-top degree. No equality on natDegree
is needed, so a true width with a vanishing quartic term is allowed.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

structure Top (P : ℝ[X]) (n : ℕ) (a b : ℝ) : Prop where
  degree : P.natDegree ≤ n+1
  lead : P.coeff (n+1) = a
  next : P.coeff n = b

namespace Top

variable {P Q : ℝ[X]} {n m : ℕ} {a b c d : ℝ}

theorem mul (h : Top P n a b) (k : Top Q m c d) :
    Top (P * Q) (n + m + 1) (a * c) (b * c + a * d) := by
  have hn := h.degree
  have hm := k.degree
  constructor
  · exact natDegree_mul_le.trans (by omega)
  · rw [show n+m+1+1 = n+1+(m+1) by omega,coeff_mul_add_eq_of_natDegree_le hn hm,
      h.lead,k.lead]
  · rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ P.coeff i*Q.coeff j) (n+m+1)]
    have ht : ({n,n+1} : Finset ℕ) ⊆ Finset.range (n+m+1+1) := by
      intro i hi
      simp at hi ⊢
      omega
    rw [← Finset.sum_subset ht]
    · simp [Finset.sum_pair (show n ≠ n+1 by omega),
        show n+m+1-n = m+1 by omega,show n+m+1-(n+1) = m by omega,
        h.next,h.lead,k.next,k.lead]
    · intro i _ hi
      simp at hi
      by_cases h₁ : n+1 < i
      · rw [coeff_eq_zero_of_natDegree_lt (hn.trans_lt h₁),zero_mul]
      · rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < n+m+1-i by omega),mul_zero]

theorem scale (h : Top P n a b) (w : ℝ) : Top (C w * P) n (w * a) (w * b) := by
  refine ⟨natDegree_mul_le.trans (by simpa using h.degree),?_,?_⟩
  · rw [coeff_C_mul,h.lead]
  · rw [coeff_C_mul,h.next]

theorem linear (t : ℝ) : Top (X - C t) 0 1 (-t) := by
  refine ⟨(natDegree_X_sub_C _).le,?_,?_⟩ <;> simp

theorem double (t : ℝ) : Top ((X - C t) ^ 2) 1 1 (-2 * t) := by
  rw [sq,show -2*t = -t*1+1*(-t) by ring]
  simpa only [one_mul] using (linear t).mul (linear t)

theorem quad (m p : ℝ) : Top (X ^ 2 - C (2 * m) * X + C p) 1 1 (-2 * m) := by
  refine ⟨by compute_degree,?_,?_⟩ <;>
    norm_num [coeff_X_pow,coeff_C,coeff_C_mul]

end Top

end
end SPR.N8.Twin
