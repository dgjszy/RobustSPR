import SPR.N8.TestPolynomial

/-!
# Strict zero and tail readings

When the constant survives, all five tests are positive at zero. When
the top survives, the odd tests have strictly negative leading coefficient.
The tail statement yields an actual finite point beyond all the other
samples. No sign is requested at a missing end.
-/

namespace SPR.N8

open Polynomial Set Filter SPR.General SPR.General.RadiusBound

noncomputable section

private theorem evenEnd_eval_zero (K : Box 8) (e : Bool) :
    (evenEnd K e).eval 0 = (parityCorner K e false).coeff 0 := by
  rw [← coeff_zero_eq_eval_zero, evenEnd, coeff_evenAxis]
  simp

private theorem oddEnd_eval_zero (K : Box 8) (o : Bool) :
    (oddEnd K o).eval 0 = (parityCorner K false o).coeff 1 := by
  rw [← coeff_zero_eq_eval_zero, oddEnd, coeff_oddAxis]
  simp

/-- Both even ends have positive constant term in a stable box. -/
theorem evenEnd_at_zero_pos {K : Box 8} (hs : K.Stable) (e : Bool) :
    0 < (evenEnd K e).eval 0 := by
  rw [evenEnd_eval_zero]
  have h := parityCorner_mem K e false
  exact Hurwitz.hurwitz_coeff_pos (hs _ h) (by rw [h.1.leadingCoeff]; norm_num)
    0 (Nat.zero_le _)

/-- Both odd ends have positive value at the zero-frequency limit. -/
theorem oddEnd_at_zero_pos {K : Box 8} (hs : K.Stable) (o : Bool) :
    0 < (oddEnd K o).eval 0 := by
  rw [oddEnd_eval_zero]
  have h := parityCorner_mem K false o
  exact Hurwitz.hurwitz_coeff_pos (hs _ h) (by rw [h.1.leadingCoeff]; norm_num)
    1 (by rw [h.2.1]; decide)
/-- For a nonzero constant coefficient all four P01 comparisons and
the P02 symmetric one are strictly positive at zero. -/
theorem comparison_signs_at_zero_of_nonzero {K : Box 8} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (hzero : (numeratorPoly D.weak).coeff 0 ≠ 0) :
    let P := comparisonEven (numeratorPoly D.weak)
    let Q := comparisonOdd (numeratorPoly D.weak)
    (∀ o, 0 < (evenComparison K P Q o).eval 0) ∧
      (∀ e, 0 < (oddComparison K P Q e).eval 0) ∧
      0 < (symmetricComparison K P Q).eval 0 := by
  let b := numeratorPoly D.weak
  have hb : IsHurwitz b := by
    obtain ⟨n, d, hn, hd, hh⟩ := weakReference_factor hs hf D
    change b = X ^ n * d at hd
    interval_cases n
    · rw [hd, pow_zero, one_mul]
      exact hh
    · exact (hzero (by change b.coeff 0 = 0; simp [hd])).elim
  have hp : 0 < (comparisonEven b).eval 0 := by
    rw [comparisonEven, if_neg hzero, ← coeff_zero_eq_eval_zero, coeff_evenAxis]
    simp only [pow_zero, one_mul, mul_zero]
    exact Hurwitz.hurwitz_coeff_pos hb (weakReference_properties hs D).2.2.1 0 (Nat.zero_le _)
  have hq : (comparisonOdd b).eval 0 = 0 := by
    rw [comparisonOdd, if_neg hzero, eval_mul, eval_X, zero_mul]
  have hE := evenEnd_at_zero_pos hs
  have hO := oddEnd_at_zero_pos hs
  change (∀ o, 0 < (evenComparison K (comparisonEven b) (comparisonOdd b) o).eval 0) ∧
    (∀ e, 0 < (oddComparison K (comparisonEven b) (comparisonOdd b) e).eval 0) ∧
    0 < (symmetricComparison K (comparisonEven b) (comparisonOdd b)).eval 0
  simp only [evenComparison, oddComparison, symmetricComparison, eval_add, eval_mul, hq,
    zero_mul, add_zero, zero_add]
  exact ⟨fun _ ↦ mul_pos (mul_pos hp (hE true)) (hE false),
    fun e ↦ mul_pos (mul_pos hp (hE e)) (add_pos (hO true) (hO false)),
    mul_pos (mul_pos (mul_pos hp (hE true)) (hE false)) (add_pos (hO true) (hO false))⟩

variable {K : Box 8} {b : ℝ[X]}

/-- Both even ends are monic quartics. -/
theorem evenEnd_top (K : Box 8) (e : Bool) : (evenEnd K e).coeff 4 = 1 := by
  have hm := parityCorner_mem K e false
  have ht : (parityCorner K e false).coeff 8 = 1 := by
    rw [← hm.2.1, coeff_natDegree, hm.1.leadingCoeff]
  rw [evenEnd, coeff_evenAxis]
  norm_num [ht]

/-- Both odd ends have a strictly negative cubic coefficient. -/
theorem oddEnd_top (hs : K.Stable) (o : Bool) : (oddEnd K o).coeff 3 < 0 := by
  have hm := parityCorner_mem K false o
  have ht := Hurwitz.hurwitz_coeff_pos (hs _ hm) (by rw [hm.1.leadingCoeff]; norm_num)
    7 (by rw [hm.2.1]; decide)
  rw [oddEnd, coeff_oddAxis]
  norm_num [ht]

/-- True top coefficient of U in the full-degree case. The first summand
has strictly smaller degree. -/
theorem oddComparison_top (K : Box 8) (e : Bool) {m : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m) :
    (oddComparison K P Q e).coeff (m+4+3) =
      P.coeff m * ((oddEnd K true).coeff 3 + (oddEnd K false).coeff 3) := by
  have he := (end_degree K e).1
  have ho (o : Bool) := (end_degree K o).2
  have h₁ : (Q * oddEnd K true * oddEnd K false).natDegree < m+4+3 := by
    have h' := natDegree_mul_le.trans (Nat.add_le_add hQ (ho true))
    exact (natDegree_mul_le.trans (Nat.add_le_add h' (ho false))).trans_lt (by omega)
  have h₂ := natDegree_mul_le.trans (Nat.add_le_add hP he)
  have h₃ := natDegree_add_le_of_degree_le (ho true) (ho false)
  rw [oddComparison, coeff_add, coeff_eq_zero_of_natDegree_lt h₁, zero_add,
    coeff_mul_add_eq_of_natDegree_le h₂ h₃, coeff_mul_add_eq_of_natDegree_le hP he,
    evenEnd_top, mul_one, coeff_add]

private theorem neg_at_top {P : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d)
    (hd' : 0 < d) (hc : P.coeff d < 0) : ∀ᶠ x in atTop, P.eval x < 0 := by
  have hdg := hd.antisymm (le_natDegree_of_ne_zero hc.ne)
  have hn : P ≠ 0 := by rintro rfl; simp at hc
  have hp : 0 < (-P).degree := by
    rw [degree_eq_natDegree (neg_ne_zero.mpr hn), natDegree_neg, hdg]
    exact_mod_cast hd'
  have hl : 0 ≤ (-P).leadingCoeff := by
    rw [leadingCoeff_neg, leadingCoeff, hdg]
    exact neg_nonneg.mpr hc.le
  filter_upwards [((-P).tendsto_atTop_of_leadingCoeff_nonneg hp hl).eventually_gt_atTop 0]
    with x hx
  rwa [eval_neg, neg_pos] at hx

/-- A full-degree weak numerator gives a strict negative U tail, whether
or not it also has an origin factor. -/
theorem oddComparison_tail (hs : K.Stable) (hb : b.natDegree ≤ 8) (ht : 0 < b.coeff 8)
    (e : Bool) : ∀ᶠ x in atTop,
      (oddComparison K (comparisonEven b) (comparisonOdd b) e).eval x < 0 := by
  let m := 4 - endLoss b
  have ht' := ht.ne'
  have hE : (comparisonEven b).natDegree ≤ m :=
    Nat.le_sub_of_add_le (comparison_axes_degree hb).1
  have hO : (comparisonOdd b).natDegree ≤ m := by
    have h : (oddAxis b).natDegree ≤ 3 := oddAxis_degree_le hb
    by_cases hz : b.coeff 0 = 0
    · simpa [comparisonOdd, hz, m, endLoss, ht'] using h
    · have hh := natDegree_mul_le (p := X) (q := oddAxis b)
      rw [natDegree_X] at hh
      simpa [comparisonOdd, hz, m, endLoss, ht'] using (show (X * oddAxis b).natDegree ≤ 4 by omega)
  have htop : (comparisonEven b).coeff m = b.coeff 8 := by
    by_cases hz : b.coeff 0 = 0 <;>
      norm_num [comparisonEven, hz, m, endLoss, ht', coeff_divX, coeff_evenAxis]
  have hbound := (comparison_degree_budgets K hb).2.1 e
  apply neg_at_top (d := m+4+3) (by dsimp only [m]; omega) (by omega)
  rw [oddComparison_top _ _ hE hO, htop]
  exact mul_neg_of_pos_of_neg ht (add_neg (oddEnd_top hs true) (oddEnd_top hs false))

variable {k : PhaseChart} {p q : ℕ} (hs : K.Stable) (hf : ¬ K.HasSPR)
  (D : K.ContactCertificate) {T : FiniteContactWitness K (numeratorPoly D.weak)}

include hs hf in
theorem Test.zero_read (h : k.Matches T) (t : Test) {v : Bool}
    (hc : t.read k p q .zero = some v) :
    Signed v ((t.poly K (numeratorPoly D.weak)).eval 0) := by
  have ho : k.offset = 0 := by
    by_contra hn
    simp [Test.read, hn] at hc
  rw [Test.read, if_pos ho] at hc
  cases hc
  have hz : (numeratorPoly D.weak).coeff 0 ≠ 0 := by
    intro hz
    rw [h.left, if_pos hz] at ho
    contradiction
  obtain ⟨hT, hU, hL⟩ := comparison_signs_at_zero_of_nonzero hs hf D hz
  cases t with
  | even o => exact hT o
  | odd e => exact hU e
  | both => exact hL

include hs in
theorem Test.tail_read (h : k.Matches T) (t : Test) {v : Bool}
    (hc : t.read k p q .tail = some v) :
    ∀ᶠ x in atTop, Signed v ((t.poly K (numeratorPoly D.weak)).eval x) := by
  cases t with
  | even | both => contradiction
  | odd e =>
    have ho : k.dropTop = 0 := by
      by_contra hn
      simp [Test.read, hn] at hc
    simp only [Test.read, if_pos ho] at hc
    cases hc
    let b := numeratorPoly D.weak
    have ht : b.coeff 8 ≠ 0 := by
      intro hz
      rw [h.right, if_pos hz] at ho
      contradiction
    have hd : b.natDegree = 8 :=
      le_antisymm (natDegree_numeratorPoly_le _) (le_natDegree_of_ne_zero ht)
    have hp : 0 < b.coeff 8 := by
      rw [← hd, coeff_natDegree]
      exact (weakReference_properties hs D).2.2.1
    exact oddComparison_tail hs hd.le hp e

end
end SPR.N8
