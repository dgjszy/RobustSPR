import SPR.General.Lift.Direction

/-!
# Explicit perturbations at a prescribed positive real point

The perturbations have values 3 and 3r at r. At -r their values
are at most -1 and exactly -r. Both have nonnegative coefficients.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial

variable {n : ℕ} {r : ℝ}

noncomputable section

/-- Perturbation for the high direction. -/
def highStep (n : ℕ) (r : ℝ) : ℝ[X] :=
  C (2/r) * X + C (r^(n + 1))⁻¹ * X^(n + 1)

/-- Perturbation for the direction divided by X. -/
def lowStep (r : ℝ) : ℝ[X] := C r + C 2 * X

theorem highStep_degree (n : ℕ) (r : ℝ) : (highStep n r).natDegree ≤ n + 1 :=
  (natDegree_add_le ..).trans (max_le
    ((natDegree_C_mul_le ..).trans (by rw [natDegree_X]; omega))
    (natDegree_C_mul_X_pow_le ..))

theorem lowStep_degree (n : ℕ) (r : ℝ) : (lowStep r).natDegree ≤ n + 1 :=
  (natDegree_add_le ..).trans (max_le (by simp)
    ((natDegree_C_mul_le ..).trans (by rw [natDegree_X]; omega)))

private theorem step_values (n : ℕ) (hr : 0 < r) :
    (highStep n r).eval r = 3 ∧ (highStep n r).eval (-r) ≤ -1 ∧
    (lowStep r).eval r = 3*r ∧ (lowStep r).eval (-r) = -r := by
  have hle : (-1 : ℝ)^(n + 1) ≤ 1 := by
    rcases Nat.even_or_odd (n+1) with h | h
    · rw [h.neg_one_pow]
    · rw [h.neg_one_pow]; norm_num
  simp only [highStep, lowStep, eval_add, eval_mul, eval_C, eval_X, eval_pow,
    div_mul_cancel₀ _ hr.ne', inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  refine ⟨by norm_num, ?_, by ring, by ring⟩
  rw [mul_neg, div_mul_cancel₀ _ hr.ne', neg_pow, mul_left_comm,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  linarith

theorem positive_perturbations {b : ℝ[X]} (hd : b.natDegree = n)
    (ht : 0 < b.coeff n) (hc : 0 < b.coeff 0) (hb : ∀ x, 0 < x → 0 < b.eval x)
    {δ : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    Positive n (b + C δ * highStep n r) ∧ Positive n (X * b + C δ * lowStep r) := by
  have hdeg : (b + C δ * highStep n r).natDegree ≤ n + 1 :=
    (natDegree_add_le ..).trans (max_le (by omega)
      ((natDegree_C_mul_le ..).trans (highStep_degree ..)))
  have hdeg' : (X * b + C δ * lowStep r).natDegree ≤ n + 1 :=
    (natDegree_add_le ..).trans (max_le
      ((natDegree_mul_le ..).trans (by rw [natDegree_X, hd, add_comm]))
      ((natDegree_C_mul_le ..).trans (lowStep_degree ..)))
  have hh : 0 < (b + C δ * highStep n r).coeff (n+1) := by
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < n+1)]
    simp only [coeff_C_mul, highStep, coeff_add, coeff_X, coeff_X_pow, if_true]
    split_ifs <;> positivity
  have hp : 0 < (X * b + C δ * lowStep r).coeff (n+1) := by
    rw [coeff_add, coeff_X_mul]
    simp only [coeff_C_mul, lowStep, coeff_add, coeff_X, coeff_C]
    split_ifs <;> positivity
  have hd₁ := hdeg.antisymm (le_natDegree_of_ne_zero hh.ne')
  have hd₂ := hdeg'.antisymm (le_natDegree_of_ne_zero hp.ne')
  constructor
  · refine ⟨hd₁, by rwa [leadingCoeff, hd₁], ?_, ?_⟩
    · simpa [highStep, coeff_X_pow] using hc
    · intro x hx
      simp only [highStep, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      have := hb x hx
      positivity
  · refine ⟨hd₂, by rwa [leadingCoeff, hd₂], ?_, ?_⟩
    · simpa [lowStep] using mul_pos hδ hr
    · intro x hx
      simp only [lowStep, eval_add, eval_mul, eval_C, eval_X]
      have := hb x hx
      positivity

theorem perturbation_values (n : ℕ) (b : ℝ[X]) {δ : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    (X * b + C δ * lowStep r).eval r = r * (b + C δ * highStep n r).eval r ∧
    (X * b + C δ * lowStep r).eval (-r) + r * (b + C δ * highStep n r).eval (-r) < 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := step_values n hr
  simp only [eval_add, eval_mul, eval_X, eval_C, h₁, h₃, h₄]
  constructor
  · ring
  · linarith only [mul_pos hr hδ, mul_le_mul_of_nonneg_left h₂ (mul_pos hr hδ).le]

end
end SPR.General.WideBoxes.RawBox
