import SPR.N8.FullPaths

/-!
# Realized estimates for twelve physical words

A strict-box estimate is obtained before passing to any boundary. The
polynomial is unscaled. The product bound works for every real argument.
For T the anchor in the second estimate is the first negative sample,
independent of what happens to the other eleven intervals in a limit.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- Uniform estimates for a saturated comparison polynomial. The parameter
d is one less than its exact degree. -/
structure FullBounds (P : ℝ[X]) (d : ℕ) (R z : ℝ) : Prop where
  pos : 0 < amplitude P (d + 1)
  upper : ∀ t, |P.eval t| ≤ amplitude P (d + 1) * (R + |t|)^(d + 1)
  gap : ∀ u, 0 ≤ u → u * (amplitude P (d + 1) * (z + u)^d) ≤ P.eval (-u)

theorem Saturates.fullBounds {P : ℝ[X]} {d : ℕ} {R : ℝ} {x : Fin (d + 2) → ℝ}
    (h : Saturates P (d + 1) R x) : FullBounds P d R (x 1) :=
  ⟨h.estimates.1, h.estimates.2.1, fun _ hu ↦ h.first_gap hu⟩

/-- The seven-degree weak alternative cannot occur in the positive interior chart. -/
theorem PhaseChart.Matches.regular {K : Box 8} {b : ℝ[X]} {T : FiniteContactWitness K b}
    (h : PhaseChart.Matches .positive T) : b.coeff 0 ≠ 0 ∧ b.coeff 8 ≠ 0 := by
  constructor
  · intro hz
    have hl := h.left
    rw [if_pos hz] at hl
    contradiction
  · intro hz
    have hr := h.right
    rw [if_pos hz] at hr
    contradiction

/-- The leading physical even coefficient is the exact amplitude of T. -/
theorem evenComparison_amplitude (K : Box 8) {b : ℝ[X]} (hb : b.natDegree ≤ 8)
    (hz : b.coeff 0 ≠ 0) (o : Bool) : amplitude ((Test.even o).poly K b) 12 = b.coeff 8 := by
  have he : (evenAxis b).natDegree ≤ 4 := evenAxis_degree_le hb
  have ho : (oddAxis b).natDegree ≤ 3 := oddAxis_degree_le hb
  have hE (u : Bool) := (end_degree K u).1
  have hO (u : Bool) := (end_degree K u).2
  have hQ : (X * oddAxis b).natDegree ≤ 4 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have h1 := natDegree_mul_le.trans (Nat.add_le_add he (hE true))
  have h2 := natDegree_mul_le.trans (Nat.add_le_add hQ (hO o))
  have h3 := natDegree_add_le_of_degree_le (hE true) (hE false)
  have h4 := natDegree_mul_le.trans (Nat.add_le_add h2 h3)
  simp only [amplitude, Test.poly, comparisonEven, comparisonOdd, if_neg hz,
    evenComparison, coeff_add]
  rw [coeff_eq_zero_of_natDegree_lt (h4.trans_lt (by decide : 4+3+4 < 12)),
    show 12 = 4+4+4 from rfl, coeff_mul_add_eq_of_natDegree_le h1 (hE false),
    coeff_mul_add_eq_of_natDegree_le he (hE true), evenEnd_top, evenEnd_top, coeff_evenAxis]
  norm_num

/-- L has amplitude the weak top coefficient times the positive sum
of the two odd leading magnitudes. -/
theorem symmetricComparison_amplitude (K : Box 8) {b : ℝ[X]} (hb : b.natDegree ≤ 8)
    (hz : b.coeff 0 ≠ 0) :
    amplitude (Test.both.poly K b) 15 =
      b.coeff 8 * (-((oddEnd K true).coeff 3 + (oddEnd K false).coeff 3)) := by
  have he : (evenAxis b).natDegree ≤ 4 := evenAxis_degree_le hb
  have ho : (oddAxis b).natDegree ≤ 3 := oddAxis_degree_le hb
  have hE (u : Bool) := (end_degree K u).1
  have hO (u : Bool) := (end_degree K u).2
  have hQ : (X * oddAxis b).natDegree ≤ 4 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have h1 := natDegree_mul_le.trans (Nat.add_le_add he (hE true))
  have h2 := natDegree_mul_le.trans (Nat.add_le_add h1 (hE false))
  have h3 := natDegree_add_le_of_degree_le (hO true) (hO false)
  have h4 := natDegree_mul_le.trans (Nat.add_le_add hQ (hO true))
  have h5 := natDegree_mul_le.trans (Nat.add_le_add h4 (hO false))
  have h6 := natDegree_add_le_of_degree_le (hE true) (hE false)
  have h7 := natDegree_mul_le.trans (Nat.add_le_add h5 h6)
  simp only [amplitude, Test.poly, comparisonEven, comparisonOdd, if_neg hz,
    symmetricComparison, coeff_add]
  rw [coeff_eq_zero_of_natDegree_lt (h7.trans_lt (by decide : 4+3+3+4 < 15)),
    show 15 = 4+4+4+3 from rfl, coeff_mul_add_eq_of_natDegree_le h2 h3,
    coeff_mul_add_eq_of_natDegree_le h1 (hE false), coeff_mul_add_eq_of_natDegree_le he (hE true),
    evenEnd_top, evenEnd_top, coeff_evenAxis, coeff_add]
  norm_num
  ring

namespace PhaseChart.Realizes

open FullPaths

variable {K : Box 8} (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  {T : FiniteContactWitness K (numeratorPoly D.weak)} {B : ReferencePhase (numeratorPoly D.weak)}
  {p q : ℕ} (h : PhaseChart.Realizes T B .positive p q)

include hs hf h

/-- Six upper-odd T words. The first gap ends at the true first upper even root. -/
theorem upper_bounds (hc : (p, q) ∈ upper) :
    FullBounds ((Test.even true).poly K (numeratorPoly D.weak)) 11
      (bandPoint hs 6 false) (bandPoint hs 0 true) := by
  have hh := of_decide_eq_true (List.all_eq_true.mp upper_checks (p, q) hc)
  obtain ⟨R, hR⟩ := h.saturates hs hf D hh
  exact hR.fullBounds

/-- The 123445566 and 133445566 lower-odd T words. -/
theorem lower_bounds (hc : (p, q) ∈ lower) :
    FullBounds ((Test.even false).poly K (numeratorPoly D.weak)) 11
      (bandPoint hs 6 false) (bandPoint hs 1 false) := by
  have hh := of_decide_eq_true (List.all_eq_true.mp lower_checks (p, q) hc)
  obtain ⟨R, hR⟩ := h.saturates hs hf D hh
  exact hR.fullBounds

/-- Three lower-odd T words for which the first contact controls the first gap. -/
theorem initial_bounds (hc : (p, q) ∈ initial) :
    FullBounds ((Test.even false).poly K (numeratorPoly D.weak)) 11
      (bandPoint hs 6 false) ((T.frequency 0)^2) := by
  have hh := of_decide_eq_true (List.all_eq_true.mp initial_checks (p, q) hc)
  obtain ⟨R, hR⟩ := h.saturates hs hf D hh
  have H := hR.fullBounds
  dsimp only [Prod.fst, Prod.snd] at H
  cases hq : (q == 8) <;> rw [hq] at H <;> exact H

/-- The word 012334566 fills fifteen gaps with the symmetric polynomial. -/
theorem long_bounds (hc : (p, q) ∈ long) :
    FullBounds (Test.both.poly K (numeratorPoly D.weak)) 14
      (bandPoint hs 6 false) ((T.frequency 0)^2) := by
  have hh := of_decide_eq_true (List.all_eq_true.mp long_checks (p, q) hc)
  obtain ⟨R, hR⟩ := h.saturates hs hf D hh
  exact hR.fullBounds

end PhaseChart.Realizes

end
end SPR.N8
