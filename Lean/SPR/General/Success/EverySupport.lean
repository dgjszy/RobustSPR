import SPR.General.CompactRows

/-!
# Successful boxes on any specified support

Use the binomial polynomial (1+s)^n itself as a common numerator.
The coefficient-one-norm perturbation can be as large as any value below
one. The estimate holds on the closed right half-plane, including zero.
-/

namespace SPR.General.Success

open Polynomial WideBoxes

noncomputable section

/-- A fixed numerator at every order, including order zero. -/
def binomial (n : ℕ) : ℝ[X] := (X + 1)^n

theorem binomial_degree (n : ℕ) : (binomial n).natDegree = n := by
  rw [binomial, natDegree_pow, show (X+1 : ℝ[X]).natDegree = 1 by
    simpa using (natDegree_X_add_C (1 : ℝ)), Nat.mul_one]

private theorem binomial_positive (n : ℕ) (i : Fin (n + 1)) :
    0 < (binomial n).coeff i := by
  have hs : IsHurwitz (binomial n) := by
    intro z hz
    have he : (z + 1)^n = 0 := by simpa [IsRoot, binomial] using hz
    have h : z + 1 = 0 := by
      by_contra hn
      exact (pow_ne_zero n hn) he
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hm : (binomial n).Monic := by simpa [binomial] using (monic_X_add_C (1 : ℝ)).pow n
  exact Hurwitz.hurwitz_coeff_pos hs (by rw [hm.leadingCoeff]; norm_num)
    _ (by rw [binomial_degree]; exact Nat.le_of_lt_succ i.isLt)

private theorem one_shift {z : ℂ} (hz : 0 ≤ z.re) :
    1 ≤ ‖z + 1‖ ∧ ‖z‖ ≤ ‖z + 1‖ := by
  constructor
  · exact (show 1 ≤ (z+1).re by simp [hz]).trans (Complex.re_le_norm _)
  · have h : ‖z‖^2 ≤ ‖z+1‖^2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      linarith
    nlinarith [norm_nonneg (z+1)]

private theorem value_sum {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (z : ℂ) :
    Segment.value p z = ∑ i : Fin (n + 1), (p.coeff i : ℂ) * z^(i : ℕ) := by
  conv_lhs => rw [← numeratorPoly_eq_of_degree hp]
  simp [Segment.value, numeratorPoly, polynomial, eval₂_finsetSum]

/-- The same absolute perturbation controls every complex right-half-plane point. -/
theorem perturbation {n : ℕ} {a : ℝ[X]} (hd : a.natDegree ≤ n)
    (h : ∑ i : Fin (n + 1), |a.coeff i - (binomial n).coeff i| < 1)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Segment.value a z - Segment.value (binomial n) z‖ < ‖Segment.value (binomial n) z‖ := by
  have hv : Segment.value (binomial n) z = (z+1)^n := by simp [Segment.value, binomial]
  obtain ⟨h₁, h₂⟩ := one_shift hz
  have hdiff : Segment.value a z - Segment.value (binomial n) z =
      ∑ i : Fin (n + 1), ((a.coeff i - (binomial n).coeff i : ℝ) : ℂ) * z^(i : ℕ) := by
    rw [value_sum hd, value_sum (binomial_degree n).le, ← Finset.sum_sub_distrib]
    simp [sub_mul]
  rw [hdiff]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ ≤ ∑ i : Fin (n + 1), |a.coeff i - (binomial n).coeff i| * ‖z+1‖^n := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h₂ _).trans
        (pow_le_pow_right₀ h₁ (Nat.le_of_lt_succ i.isLt))) (abs_nonneg _)
    _ < ‖Segment.value (binomial n) z‖ := by
      rw [← Finset.sum_mul, hv, norm_pow]
      exact mul_lt_of_lt_one_left (pow_pos (zero_lt_one.trans_le h₁) _) h

private theorem positive_ratio {x y : ℂ} (h : ‖x - y‖ < ‖y‖) : 0 < (y / x).re := by
  have hx : x ≠ 0 := fun hx ↦ by simp [hx] at h
  have hy : 0 < ‖y‖ := (norm_nonneg _).trans_lt h
  have hv : (y * star (y - x)).re < ‖y‖^2 := by
    refine (Complex.re_le_norm _).trans_lt ?_
    rw [norm_mul, norm_star, norm_sub_rev, pow_two]
    exact mul_lt_mul_of_pos_left h hy
  rw [star_sub, mul_sub, Complex.sub_re, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hv
  have hp : 0 < (y * star x).re := by rw [Complex.star_def]; linarith
  rw [Complex.div_re, ← add_div]
  exact div_pos (by simpa [Complex.mul_re] using hp) (Complex.normSq_pos.mpr hx)

/-- One coefficient-norm inequality gives both stability and the prescribed solution. -/
theorem binomial_works {n : ℕ} {a : ℝ[X]} (hd : a.natDegree ≤ n)
    (h : ∑ i : Fin (n + 1), |a.coeff i - (binomial n).coeff i| < 1) :
    IsHurwitz a ∧ ∀ w : ℝ, 0 < ratioRe a (binomial n) w := by
  constructor
  · intro z hz
    by_contra! hright
    have he : Segment.value a z = 0 := by simpa [Segment.value, IsRoot, eval_map] using hz
    have hn := perturbation hd h hright
    simp [he] at hn
  · intro w
    exact positive_ratio (perturbation hd h (z := Complex.I * (w : ℂ)) (by simp))

/-- Every prescribed set of powers occurs in a successful independent box.
The lower list itself supplies a single numerator, regardless of the support. -/
theorem every_support {n : ℕ} (S : Finset (Fin (n + 1))) :
    ∃ K : RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
      (binomial n).natDegree = n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (binomial n) w := by
  let r : ℝ := 1 / (2 * (n + 1 : ℝ))
  have hr : 0 < r := by unfold r; positivity
  let B : RawBox n := {
    lower i := (binomial n).coeff i
    upper i := (binomial n).coeff i + if i ∈ S then r else 0
    positive := binomial_positive n
    ordered := by
      intro i
      split
      · exact le_add_of_nonneg_right hr.le
      · simp }
  have hw (a : ℝ[X]) (ha : B.Contains a) :
      ∑ i : Fin (n + 1), |a.coeff i - (binomial n).coeff i| < 1 := by
    calc
      _ ≤ ∑ _ : Fin (n + 1), r := by
        apply Finset.sum_le_sum
        intro i _
        have hi := ha.2 i
        simp only [B] at hi
        rw [abs_of_nonneg (sub_nonneg.mpr hi.1)]
        split_ifs at hi <;> linarith
      _ < 1 := by
        simp [r]
        field_simp
        linarith
  refine ⟨B, fun a ha ↦ (binomial_works ha.1.le (hw a ha)).1, ?_, binomial_degree n,
    fun a ha ↦ (binomial_works ha.1.le (hw a ha)).2⟩
  intro i
  by_cases h : i ∈ S <;> simp [B, h, hr]

end
end SPR.General.Success
