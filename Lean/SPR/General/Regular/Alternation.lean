import SPR.General.FiniteContactMoment

/-!
# Leading sign at a row of alternating values

A polynomial of degree at most n with strictly positive coefficient
at n cannot attain the opposite sign pattern at n+1 ordered nodes.
Weak inequalities suffice. The proof is a single divided difference.
-/

namespace SPR.General.Regular

open Polynomial

variable {n m : ℕ} {p q : ℝ[X]}

/-- Degree bound together with a positive top coefficient. -/
structure Top (n : ℕ) (p : ℝ[X]) : Prop where
  degree : p.natDegree ≤ n
  pos : 0 < p.coeff n

theorem Top.mul (hp : Top n p) (hq : Top m q) : Top (n + m) (p * q) := by
  refine ⟨(natDegree_mul_le ..).trans (add_le_add hp.degree hq.degree), ?_⟩
  rw [coeff_mul_add_eq_of_natDegree_le hp.degree hq.degree]
  exact mul_pos hp.pos hq.pos

theorem Top.add (hp : Top n p) (hq : Top n q) : Top n (p + q) := by
  refine ⟨(natDegree_add_le ..).trans (max_le hp.degree hq.degree), ?_⟩
  rw [coeff_add]
  exact add_pos hp.pos hq.pos

/-- A low-degree perturbation cannot reverse the final sign. -/
theorem Top.lower (hq : Top n q) (hp : p.natDegree < n) : Top n (p + q) := by
  refine ⟨(natDegree_add_le ..).trans (max_le hp.le hq.degree), ?_⟩
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt hp, zero_add]
  exact hq.pos

theorem Top.exclusion (hp : Top n p) {v : Fin (n + 1) → ℝ} (hv : StrictMono v)
    (hh : ∀ i, (-1 : ℝ) ^ (n - i.val) * p.eval (v i) ≤ 0) : False := by
  classical
  have hd : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp.degree)
  have he : p.coeff n = ∑ i, p.eval (v i) / nodeDenominator v i := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nodeDenominator]
      using Lagrange.coeff_eq_sum hv.injective.injOn hd
  apply hp.pos.not_ge
  rw [he]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have h := signed_nodeDenominator_pos hv i
  rw [Nat.add_sub_cancel] at h
  have hn : (-1 : ℝ) ^ (n - i.val) ≠ 0 := by simp
  rw [← mul_div_mul_left _ _ hn]
  exact div_nonpos_of_nonpos_of_nonneg (hh i) h.le

end SPR.General.Regular
