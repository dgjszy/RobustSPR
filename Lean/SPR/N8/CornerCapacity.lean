import SPR.N8.SourcePhaseBands
import SPR.N8.ComparisonAxes

/-!
# Positive contact capacity of a true corner

The two losses at the ends have different sources. Divide out the zero root
when the reference constant vanishes. When the reference is proper the
remaining degree drops again. Positive contacts are still double roots.
-/

namespace SPR.N8

open Polynomial Set Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

/-- Physical pairing in the squared-frequency coordinate after removing
the mandatory origin factor. -/
def reducedSpectrum (a b : ℝ[X]) :=
  comparisonEven b * evenAxis a + comparisonOdd b * oddAxis a

/-- At positive squared frequencies the reduced and actual spectra differ
only by the prescribed strictly positive factor. -/
theorem pairing_reducedSpectrum (a b : ℝ[X]) {x : ℝ} (hx : 0 ≤ x) :
    Segment.pairing a b (Real.sqrt x) =
      (if b.coeff 0 = 0 then x else 1) * (reducedSpectrum a b).eval x := by
  rw [pairing_axes, Real.sq_sqrt hx]
  by_cases hz : b.coeff 0 = 0
  · rw [evenAxis_eval_zero_case hz]
    simp only [reducedSpectrum, eval_add, eval_mul, comparisonOdd, if_pos hz]
    ring
  · simp only [reducedSpectrum, eval_add, eval_mul, comparisonOdd, comparisonEven,
      if_neg hz, eval_X]
    ring

theorem reducedSpectrum_degree {a b : ℝ[X]} (ha : a.natDegree ≤ 8)
    (hb : b.natDegree ≤ 8) : (reducedSpectrum a b).natDegree + endLoss b ≤ 8 := by
  obtain ⟨h₁, h₂⟩ := comparison_axes_degree hb
  have he : (evenAxis a).natDegree ≤ 4 := evenAxis_degree_le ha
  have ho : (oddAxis a).natDegree ≤ 3 := oddAxis_degree_le ha
  have h₃ := natDegree_mul_le (p := comparisonEven b) (q := evenAxis a)
  have h₄ := natDegree_mul_le (p := comparisonOdd b) (q := oddAxis a)
  have h₅ := natDegree_add_le (comparisonEven b * evenAxis a) (comparisonOdd b * oddAxis a)
  unfold reducedSpectrum
  omega

variable {K : Box 8} {a b : ℝ[X]}

/-- The reduced spectrum is nonzero even when both ends are missing. -/
theorem reducedSpectrum_ne_zero (hs : K.Stable) (ha : K.Contains a)
    (hb : b.natDegree ≤ 8) (hn : b ≠ 0) : reducedSpectrum a b ≠ 0 := by
  intro h
  apply pairingSpectrum_ne_zero ha.1 ha.2.1 (hs a ha) hb hn
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0 : ℝ)).mono
  intro x hx
  have hx' : 0 < x := hx
  change (pairingSpectrum 8 a b).eval x = (0 : ℝ[X]).eval x
  have he := pairingSpectrum_eval_frequency ha.2.1.le hb (Real.sqrt x)
  rw [Real.sq_sqrt hx'.le] at he
  rw [he, pairing_reducedSpectrum a b hx'.le, h, eval_zero, mul_zero]

theorem reducedSpectrum_nonneg (hs : K.Stable) (ha : K.Contains a)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) :
    ∀ x, 0 ≤ x → 0 ≤ (reducedSpectrum a b).eval x := by
  have pos (x : ℝ) (hx : 0 < x) : 0 ≤ (reducedSpectrum a b).eval x := by
    rw [reducedSpectrum, eval_add, eval_mul, eval_mul]
    exact comparison_axes_nonneg hs ha hw hx
  intro x hx
  rcases hx.eq_or_lt with h | h
  · subst x
    apply ge_of_tendsto ((reducedSpectrum a b).continuous.continuousWithinAt
      (s := Ioi (0 : ℝ)) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with y hy using pos y hy
  · exact pos x h

/-- The exact even-degree budget applies to each physical denominator. -/
theorem card_reduced_contacts_le (hs : K.Stable) (ha : K.Contains a)
    (hb : b.natDegree ≤ 8) (hn : b ≠ 0)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w)
    (S : Finset ℝ) (hS : ∀ x ∈ S, 0 < x ∧ Segment.pairing a b (Real.sqrt x) = 0) :
    S.card ≤ (8 - endLoss b) / 2 := by
  have hd := reducedSpectrum_degree ha.2.1.le hb
  apply card_nonnegative_contacts_le (reducedSpectrum_ne_zero hs ha hb hn) (by omega)
    (reducedSpectrum_nonneg hs ha hw)
  intro x hx
  obtain ⟨h, he⟩ := hS x hx
  rw [pairing_reducedSpectrum _ _ h.le] at he
  have hp : 0 < if b.coeff 0 = 0 then x else 1 := by split <;> positivity
  exact ⟨h, (mul_eq_zero.mp he).resolve_left hp.ne'⟩

/-- Each reference quadrant satisfies the reduced degree budget,
since the entire quadrant uses the same physical corner. -/
theorem FiniteContactWitness.card_quadrant_le {K : Box 8} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (q : ℕ) : ((finiteContactIndices (numeratorPoly D.weak)).filter
      (fun i ↦ phaseCell (B.angle (T.frequency i)) % 4 = q)).card ≤
        (8 - endLoss (numeratorPoly D.weak)) / 2 := by
  classical
  let I := (finiteContactIndices (numeratorPoly D.weak)).filter
    (fun i ↦ phaseCell (B.angle (T.frequency i)) % 4 = q)
  let f (i : Fin 9) := (T.frequency i) ^ 2
  let a := parityCorner K (quadrantEvenNegative q) (quadrantOddNegative q)
  have ha : K.Contains a := parityCorner_mem K _ _
  have hinj : Set.InjOn f I := by
    intro i hi j hj h
    have hi' := (Finset.mem_filter.mp hi).1
    have hj' := (Finset.mem_filter.mp hj).1
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact ((T.ordered i hi' j hj' hlt).ne h).elim
    · exact heq
    · exact ((T.ordered j hj' i hi' hgt).ne h.symm).elim
  obtain ⟨hb, _, _, hweak, _⟩ := weakReference_properties hs D
  change I.card ≤ (8 - endLoss (numeratorPoly D.weak)) / 2
  rw [← Finset.card_image_of_injOn hinj]
  apply card_reduced_contacts_le hs ha (natDegree_numeratorPoly_le _) hb
    hweak
  intro x hx
  obtain ⟨i, hI, rfl⟩ := Finset.mem_image.mp hx
  have ⟨hi, hq⟩ := Finset.mem_filter.mp hI
  have hq' : q % 4 = q := by rw [← hq, Nat.mod_mod]
  have hden : T.denominator i = a := by
    have h := T.phase_corner hs hf D B hi
    simpa only [a, quadrantEvenNegative, quadrantOddNegative, hq, hq'] using h
  have hphys := T.physical i hi
  have hw := hphys.1
  have ⟨he, ho⟩ := physical_height_axes hw.ne' hphys.2.2.2
  refine ⟨sq_pos_of_pos hw, ?_⟩
  have hc := pairing_of_contact_height (f := numeratorPoly D.weak) he ho
  rw [hden, mul_comm (oddAxis (numeratorPoly D.weak)), sub_self, eval_zero, mul_zero] at hc
  simpa only [f, Real.sqrt_sq hw.le] using hc

end

end SPR.N8
