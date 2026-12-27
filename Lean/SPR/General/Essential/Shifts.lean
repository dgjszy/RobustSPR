import SPR.General.Essential.Rank

/-!
# Translation directions preserving both endpoints

Given a polynomial P of degree at most n-2, a simultaneous translation
of all sources can contribute precisely x(1-x) P(x) to the compactified
pairing with a weak numerator. Both end coefficients of the translation
vanish. The proof removes two terms using a single multiple of b.
-/

namespace SPR.General.Essential

open Polynomial WideBoxes Regular RadiusBound Set

noncomputable section

variable {n : ℕ} {K : RawBox n} {b : ℝ[X]}

private theorem det_sub (b f : ℝ[X]) (q : ℝ) : Loss.det b (f - C q * b) = Loss.det b f := by
  have he : evenAxis (f - C q * b) = evenAxis f - C q * evenAxis b := by
    ext j
    simp only [coeff_evenAxis, coeff_sub, coeff_C_mul]
    ring
  have ho : oddAxis (f - C q * b) = oddAxis f - C q * oddAxis b := by
    ext j
    simp only [coeff_oddAxis, coeff_sub, coeff_C_mul]
    ring
  rw [Loss.det, he, ho, Loss.det]
  ring

/-- Drop both top terms in a lift of a determinant of degree at most n-2. -/
theorem short_lift (H : Weak K b) {P : ℝ[X]} (hd : P.natDegree ≤ n - 2) :
    ∃ f : ℝ[X], f.natDegree ≤ n - 2 ∧ Loss.det b f = P := by
  have hn := H.order
  obtain ⟨f, hf, he⟩ := lift H (P := P) (by omega)
  have ht := (inner H (j := n - 1) (by omega) le_rfl).ne'
  let q := f.coeff (n - 1) / b.coeff (n - 1)
  have h : b.coeff (n - 1) * f.coeff n - b.coeff n * f.coeff (n - 1) = 0 := by
    rw [← Loss.det_top (by omega) H.degree hf, he]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨f - C q * b, ?_, (det_sub b f q).trans he⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub, coeff_C_mul]
  rcases (show i = n - 1 ∨ i = n ∨ n < i by omega) with rfl | hi' | hu
  · unfold q
    rw [div_mul_cancel₀ _ ht, sub_self]
  · subst i
    apply mul_left_cancel₀ ht
    rw [mul_zero, mul_sub, mul_comm q, mul_left_comm (b.coeff (n - 1)) (b.coeff n)]
    unfold q
    rw [mul_div_cancel₀ _ ht]
    exact h
  · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hu),
      coeff_eq_zero_of_natDegree_lt (H.degree.trans_lt hu)]
    ring

private theorem rotated (f b : ℝ[X]) (w : ℝ) :
    Segment.pairing (X * (-f)) b w = w^2 * (Loss.det b f).eval (w^2) := by
  have he : evenAxis (-f) = -evenAxis f := by ext j; simp [coeff_evenAxis]
  have ho : oddAxis (-f) = -oddAxis f := by ext j; simp [coeff_oddAxis]
  rw [pairing_axes, evenAxis_X_mul, oddAxis_X_mul, he, ho, Loss.det]
  simp only [eval_mul, eval_sub, eval_neg, eval_X]
  ring

/-- The effect of translating the denominator by the given coefficient vector. -/
def pay (b : ℝ[X]) (v : RowSpace n) (x : ℝ) : ℝ :=
  rowDot (compactRow (numeratorPoly v) x) (vec n b)

/-- The available effects include the complete subspace zero at both ends. -/
theorem shift (H : Weak K b) {P : ℝ[X]} (hd : P.natDegree ≤ n - 2) :
    ∃ v : RowSpace n, ∀ x ∈ Icc (0 : ℝ) 1, pay b v x = x * (1 - x) * P.eval x := by
  have hn := H.order
  obtain ⟨f, hf, he⟩ := short_lift H (compactPullback_degree_le (n - 2) P)
  let d := X * (-f)
  have hd' : d.natDegree < n := by
    have h := natDegree_mul_le (p := X) (q := -f)
    rw [natDegree_X, natDegree_neg] at h
    change (X * -f).natDegree < n
    omega
  refine ⟨vec n d, fun x hx ↦ ?_⟩
  rw [pay, from_vec hd'.le]
  rcases hx.2.eq_or_lt with rfl | hu
  · rw [rowDot_compactRow_one hd'.le, coeff_eq_zero_of_natDegree_lt hd']
    ring
  obtain ⟨w, rfl⟩ := finite_compactification_surj hx.1 hu
  rw [rowDot_at_frequency hd'.le, from_vec H.degree, rotated, he,
    ← eval_compactPullback hd (sq_nonneg w)]
  have hpow : (1 + w^2)^n = (1 + w^2)^(n-2) * (1 + w^2)^2 := by
    rw [← pow_add, Nat.sub_add_cancel (show 2 ≤ n by omega)]
  rw [hpow]
  field_simp
  ring

end

end SPR.General.Essential
