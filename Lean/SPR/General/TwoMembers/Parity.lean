import SPR.General.TwoMembers.Pair
import SPR.General.Split.Bands
import SPR.General.Success.LeadingTerm

/-!
# Relative degree one for every box with a fixed parity

At each physical frequency the denominator occupies a line segment.
The two extreme values are attained by two fixed alternating members,
even if the leading coefficient moves. The strict proper numerator for
that pair therefore works on the full box.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Segment Split RadiusBound

variable {n : ℕ} {K : RawBox n}

private theorem on_line {x f r a b : ℝ} (hi : |x - f| ≤ r)
    (hl : 0 < a * (f + -1 * r) + b) (hu : 0 < a * (f + 1 * r) + b) :
    0 < a * x + b := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hi
  rcases le_total 0 a with ha | ha
  · linarith only [hl, mul_le_mul_of_nonneg_left h₁ ha]
  · linarith only [hu, mul_le_mul_of_nonpos_left h₂ ha]

private theorem zero_radius {p : ℕ} (hp : p ≤ 1)
    (hf : ∀ i : Fin (n + 1), i.val % 2 = p → K.lower i = K.upper i) (t : ℝ) :
    (part n p K.lower K.upper).radius t = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have he := hf (power n p j) (by simp only [power]; omega)
  simp only [part, he, sub_self, zero_div, zero_mul]

/-- A fixed parity suffices for the existence of a common strict proper
numerator, including at frequency zero. -/
theorem proper_parity (hn : 1 ≤ n) (hs : K.Stable)
    (hf : (∀ i : Fin (n + 1), i.val % 2 = 0 → K.lower i = K.upper i) ∨
      (∀ i : Fin (n + 1), i.val % 2 = 1 → K.lower i = K.upper i)) :
    ∃ b : ℝ[X], b.natDegree + 1 = n ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  obtain ⟨b, hd, hl, hu⟩ := proper_pair hn hs
    (point_mem K (by norm_num : |(-1 : ℝ)| ≤ 1) (by norm_num : |(-1 : ℝ)| ≤ 1))
    (point_mem K (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : |(1 : ℝ)| ≤ 1))
  refine ⟨b, hd, fun a ha ↦ (frequencySPR_iff_pairing_pos (hs _ ha)).mpr ?_⟩
  intro w
  have low := hl w
  have high := hu w
  have e (x : ℝ) := point_eval hn (p := 0) zero_le_one K x x (w^2)
  have o (x : ℝ) := point_eval hn (p := 1) le_rfl K x x (w^2)
  have he := in_interval hn (p := 0) zero_le_one ha (sq_nonneg w)
  have ho := in_interval hn (p := 1) le_rfl ha (sq_nonneg w)
  simp only [axisPoly, if_true, one_ne_zero, if_false] at e o he ho
  rw [pairing_axes, e, o] at low high
  rw [pairing_axes]
  rcases hf with h | h
  · rw [zero_radius zero_le_one h] at he
    have hz := sub_eq_zero.mp (abs_nonpos_iff.mp he)
    simp only [zero_radius zero_le_one h, mul_zero, add_zero] at low high
    rw [hz, add_comm]
    rw [add_comm] at low high
    exact on_line ho low high
  · rw [zero_radius le_rfl h] at ho
    have hz := sub_eq_zero.mp (abs_nonpos_iff.mp ho)
    simp only [zero_radius le_rfl h, mul_zero, add_zero] at low high
    rw [hz]
    exact on_line he low high

end SPR.General.WideBoxes.RawBox
