import SPR.N8.Gram.Digits

/-!
# Absolute coefficient bounds for the quadratic test
-/

namespace SPR.N8.Gram

noncomputable section

open SPR.N6.Tail SPR.N6.Tail.TermEncoding
open scoped Pointwise

open MvPolynomial

/-- A finite sum never costs more than the sum of the absolute budgets. -/
theorem sumMass {α : Type} (s : Finset α) (f : α → M) :
    coefficientMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficientMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficientMass]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coefficientMass_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem massMul (p q : M) :
    coefficientMass (p * q) ≤ coefficientMass p * coefficientMass q := by
  classical
  have he : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      monomial (i + j) (p.coeff i * q.coeff j) := by
    simp_rw [← monomial_mul, ← Finset.mul_sum, support_sum_monomial_coeff, ← Finset.sum_mul,
      support_sum_monomial_coeff]
  rw [he]
  apply (sumMass _ _).trans
  rw [coefficientMass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply (sumMass _ _).trans
  rw [coefficientMass, Finset.mul_sum]
  simp only [coefficientMass_monomial, Int.natAbs_mul, le_refl]

theorem massSub (p q : M) :
    coefficientMass (p - q) ≤ coefficientMass p + coefficientMass q := by
  have h : coefficientMass (-q) = coefficientMass q := by
    unfold coefficientMass
    simp [MvPolynomial.support_neg]
  rw [sub_eq_add_neg]
  exact (coefficientMass_add_le _ _).trans_eq (by rw [h])

/-- Keep exactly the positive coefficients of the deficit. -/
def pos (p : M) : M := ∑ e ∈ p.support, monomial e (max (p.coeff e) 0)

theorem coeffPos (p : M) (m : E) : (pos p).coeff m = max (p.coeff m) 0 := by
  classical
  rw [pos, coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single_of_mem m hm]
    · simp
    · intro i _ h
      simp [coeff_monomial, Ne.symm h]
  · have he := not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr hm)
    rw [he, max_self]
    exact Finset.sum_eq_zero fun i hi => by
      have h : i ≠ m := by rintro rfl; contradiction
      simp [coeff_monomial, Ne.symm h]

theorem posSupport (p : M) : (pos p).support ⊆ p.support := by
  intro i hi
  rw [mem_support_iff, coeffPos] at hi
  rw [mem_support_iff]
  omega

theorem massPos (p : M) : coefficientMass (pos p) ≤ coefficientMass p := by
  rw [pos]
  apply (sumMass _ _).trans
  exact Finset.sum_le_sum fun i _ => by rw [coefficientMass_monomial]; omega

theorem posEval (p : M) {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    p.eval₂ (Int.castRingHom ℝ) x ≤ (pos p).eval₂ (Int.castRingHom ℝ) x := by
  rw [eval₂_eq, pos, eval₂_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [eval₂_monomial]
  apply mul_le_mul_of_nonneg_right
  · simp
  · exact Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _

end
end SPR.N8.Gram
