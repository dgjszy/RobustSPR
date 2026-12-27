import SPR.N8.SignedEvaluation

/-!
# The physical polynomials behind the five tests

Each test uses the same reduced pairing axes throughout. A zero in a
source axis forces strict positivity of the complementary product.
The value at a contact uses the signs of both weak axes, not just the
name of the minimizing corner.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- The five actual comparison polynomials of a physical source and reference. -/
def Test.poly (K : Box 8) (b : ℝ[X]) : Test → ℝ[X]
  | .even o => evenComparison K (comparisonEven b) (comparisonOdd b) o
  | .odd e => oddComparison K (comparisonEven b) (comparisonOdd b) e
  | .both => symmetricComparison K (comparisonEven b) (comparisonOdd b)

variable {K : Box 8} {b : ℝ[X]} {k : PhaseChart} {p q : ℕ}

/-- A matching chart deducts exactly the two actual endpoint losses. -/
theorem Test.degree {T : FiniteContactWitness K b} (h : k.Matches T)
    (hb : b.natDegree ≤ 8) (t : Test) : (t.poly K b).natDegree ≤ t.budget k := by
  obtain ⟨he, ho, hl⟩ := comparison_degree_budgets K hb
  rw [h.loss] at he ho hl
  cases t with
  | even u => exact Nat.le_sub_of_add_le (he u)
  | odd u => exact Nat.le_sub_of_add_le (ho u)
  | both => exact Nat.le_sub_of_add_le hl

private theorem axes_not_both_zero {a : ℝ[X]} (ha : IsHurwitz a) {x : ℝ} (hx : 0 < x) :
    ¬ ((evenAxis a).eval x = 0 ∧ (oddAxis a).eval x = 0) := by
  rintro ⟨he, ho⟩
  apply Segment.value_ne_zero ha (z := axis (Real.sqrt x)) (by simp [axis])
  apply Complex.ext
  · rw [axis, value_evenAxis, Real.sq_sqrt hx.le, he, Complex.zero_re]
  · rw [axis, value_oddAxis, Real.sq_sqrt hx.le, ho, mul_zero, Complex.zero_im]


variable (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  {T : FiniteContactWitness K (numeratorPoly D.weak)} {B : ReferencePhase (numeratorPoly D.weak)}

include hs hf

/-- On a physical root the complementary product in the reduced spectrum
is strictly positive, for either choice of complementary endpoint. -/
theorem strict_product_at_root (x : ℝ) (hx : 0 < x) (u v : Bool) :
    let b := numeratorPoly D.weak
    ((evenEnd K u).eval x = 0 → 0 < (comparisonOdd b).eval x * (oddEnd K v).eval x) ∧
    ((oddEnd K u).eval x = 0 → 0 < (comparisonEven b).eval x * (evenEnd K v).eval x) := by
  let b := numeratorPoly D.weak
  have hw := (weakReference_properties hs D).2.2.2.1
  have hw' (e o : Bool) := comparison_axes_nonneg hs (parityCorner_mem K e o) hw hx
  simp only [evenAxis_parityCorner, oddAxis_parityCorner] at hw'
  obtain ⟨h₁, h₂⟩ := reference_root_strict_pairing hs hf D hx
  constructor
  · intro he
    have hh := hw' u v
    rw [he, mul_zero, zero_add] at hh
    refine lt_of_le_of_ne hh fun heq ↦ ?_
    have hG : (oddAxis b).eval x ≠ 0 := by
      intro hz
      have ht := h₂ hz u
      rw [he, mul_zero] at ht
      exact lt_irrefl _ ht
    have hQ : (comparisonOdd b).eval x ≠ 0 := by
      unfold comparisonOdd
      split_ifs
      · exact hG
      · rw [eval_mul, eval_X]
        exact mul_ne_zero hx.ne' hG
    have hz := (mul_eq_zero.mp heq.symm).resolve_left hQ
    have hbad := hs _ (parityCorner_mem K u v)
    exact (axes_not_both_zero hbad hx) ⟨by rw [evenAxis_parityCorner]; exact he,
      by rw [oddAxis_parityCorner]; exact hz⟩
  · intro ho
    have hh := hw' v u
    rw [ho, mul_zero, add_zero] at hh
    refine lt_of_le_of_ne hh fun heq ↦ ?_
    have hF : (evenAxis b).eval x ≠ 0 := by
      intro hz
      have ht := h₁ hz u
      rw [ho, mul_zero] at ht
      exact lt_irrefl _ ht
    have hP : (comparisonEven b).eval x ≠ 0 := by
      by_cases h : b.coeff 0 = 0
      · intro hz
        apply hF
        rw [evenAxis_eval_zero_case h, hz, mul_zero]
      · simpa only [comparisonEven, if_neg h] using hF
    have hz := (mul_eq_zero.mp heq.symm).resolve_left hP
    have hbad := hs _ (parityCorner_mem K v u)
    exact (axes_not_both_zero hbad hx) ⟨by rw [evenAxis_parityCorner]; exact hz,
      by rw [oddAxis_parityCorner]; exact ho⟩

/-- The signs of the reduced weak axes coincide with the quadrant table. -/
theorem PhaseChart.Realizes.signed_axes (h : PhaseChart.Realizes T B k p q)
    (i : Fin k.rows) :
    let x := (T.frequency (k.rowIndex i))^2
    let b := numeratorPoly D.weak
    Signed (quadrantEvenNegative (k.cell p q i)) ((comparisonEven b).eval x) ∧
      Signed (quadrantOddNegative (k.cell p q i)) ((comparisonOdd b).eval x) := by
  let j := k.rowIndex i
  let w := T.frequency j
  let b := numeratorPoly D.weak
  have hw : 0 < w := (T.physical j (h.mem i)).1
  have hx := sq_pos_of_pos hw
  obtain ⟨he, ho⟩ := axis_values_of_phase hw (B.value w)
  have hsign := (T.phase_cells hs hf D B (h.mem i)).1.trig_signs
  rw [h.cells i] at hsign
  have hpos := B.amplitude_pos hw
  have hp := (T.phase_off_axes hs hf D B (h.mem i))
  have hE : Signed (quadrantEvenNegative (k.cell p q i)) ((evenAxis b).eval (w^2)) := by
    rw [he]
    exact Signed.pos_mul hpos (Signed.of_decide hp.1 hsign.1)
  have hO : Signed (quadrantOddNegative (k.cell p q i)) ((oddAxis b).eval (w^2)) := by
    rw [ho]
    exact Signed.pos_mul (div_pos hpos hw) (Signed.of_decide hp.2.1 hsign.2)
  by_cases hz : b.coeff 0 = 0
  · rw [evenAxis_eval_zero_case hz] at hE
    change Signed _ ((comparisonEven b).eval (w^2)) ∧ Signed _ ((comparisonOdd b).eval (w^2))
    rw [comparisonOdd, if_pos hz]
    refine ⟨?_, hO⟩
    unfold Signed at hE ⊢
    split_ifs at hE ⊢
    · exact neg_of_mul_neg_right hE hx.le
    · exact pos_of_mul_pos_right hE hx.le
  · change Signed _ ((comparisonEven b).eval (w^2)) ∧ Signed _ ((comparisonOdd b).eval (w^2))
    rw [comparisonOdd, if_neg hz, eval_mul, eval_X, comparisonEven, if_neg hz]
    exact ⟨hE, Signed.pos_mul hx hO⟩

/-- Every defined contact reading is strict for the actual comparison polynomial. -/
theorem PhaseChart.Realizes.contact_read (h : PhaseChart.Realizes T B k p q)
    (i : Fin k.rows) (t : Test) {v : Bool}
    (hc : t.atContact (k.cell p q i) = some v) :
    Signed v ((t.poly K (numeratorPoly D.weak)).eval ((T.frequency (k.rowIndex i))^2)) := by
  obtain ⟨he, ho⟩ := h.signed_axes hs hf D i
  obtain ⟨hT, hU, hL⟩ := T.comparison_signs hs hf D (h.mem i)
  have hne {n : Bool} {x : ℝ} (hx : Signed n x) : decide (x < 0) = n := by
    cases n
    · exact decide_eq_false_iff_not.mpr (not_lt_of_gt hx)
    · exact decide_eq_true hx
  rw [hne ho] at hT
  rw [hne he] at hU
  cases t with
  | even o =>
    simp only [Test.atContact] at hc
    split at hc
    · cases hc
      subst o
      exact he.opposite hT
    · contradiction
  | odd e =>
    simp only [Test.atContact] at hc
    split at hc
    · cases hc
      subst e
      exact ho.opposite hU
    · contradiction
  | both =>
    have hl := (he.mul ho).opposite hL
    simp only [Test.atContact, Option.some.injEq] at hc
    rw [← hc]
    have eq (a b : Bool) : (!(a != b)) = (a == b) := by decide +revert
    rw [eq] at hl
    exact hl

end
end SPR.N8
