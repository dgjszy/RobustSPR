import SPR.General.Lift.Reversal

/-!
# Restoring the top term with no changes to the lower coefficients

This argument uses compactness for a box of arbitrary order. The
perturbation direction works at the only compact endpoint missing
from the finite - frequency requirement.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set

variable {n : ℕ} {K : RawBox n} {b : ℝ[X]}

private theorem along_segment (v d : RowSpace n)
    (h₀ : ∀ r ∈ K.rows, 0 ≤ rowDot r v)
    {δ : ℝ} (hδ : 0 < δ) (h₁ : ∀ r ∈ K.rows, 0 < rowDot r (v + δ • d))
    {e : ℝ} (he : 0 < e) (hed : e ≤ δ) : ∀ r ∈ K.rows, 0 < rowDot r (v + e • d) := by
  intro r hr
  have hh (x : ℝ) : rowDot r (v + x • d) = rowDot r v + x * rowDot r d := by
    simp only [rowDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hp := h₁ r hr
  rw [hh] at hp ⊢
  apply pos_of_mul_pos_right _ hδ.le
  linarith only [mul_pos he hp, mul_nonneg (sub_nonneg.mpr hed) (h₀ r hr)]

/-- Uniformly add only a small positive top coefficient.
The same numerator works for all members and all finite real frequencies. -/
theorem pad_leading (hs : K.Stable) (hd : b.natDegree < n)
    (hb : ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
      (b + C e * X^n).natDegree = n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a (b + C e * X^n) w := by
  let v : RowSpace n := fun j ↦ b.coeff j
  let d : RowSpace n := fun j ↦ (X^n : ℝ[X]).coeff j
  have hv : numeratorPoly v = b := numeratorPoly_eq_of_degree hd.le
  have hh (r : RowSpace n) (hr : r ∈ K.rows) :
      0 ≤ rowDot r v ∧ (rowDot r v = 0 → 0 < rowDot r d) := by
    obtain ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩ := hr
    change x ∈ Icc (0 : ℝ) 1 at hx
    let a := numeratorPoly q
    have ha : K.Contains a := K.contains_polynomial q (fun i ↦ ⟨hq.1 i, hq.2 i⟩)
    change 0 ≤ rowDot (compactRow a x) v ∧
      (rowDot (compactRow a x) v = 0 → 0 < rowDot (compactRow a x) d)
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, rowDot_compactRow_zero]
      have h₀ := mul_pos (zero_pos ha (hb _ ha 0)) (K.coeff_pos ha 0)
      exact ⟨h₀.le, fun he ↦ (h₀.ne' he).elim⟩
    rcases lt_or_eq_of_le hx.2 with h' | h'
    · obtain ⟨w, _, rfl⟩ := Loss.physical_point ⟨h, h'⟩
      rw [rowDot_at_frequency ha.1.le, hv]
      have hp := (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mp (hb a ha) w
      have ht := div_pos hp (show 0 < (1 + w^2)^n by positivity)
      exact ⟨ht.le, fun he ↦ (ht.ne' he).elim⟩
    · rw [h', rowDot_compactRow_one ha.1.le, rowDot_compactRow_one ha.1.le]
      have h₁ : v (Fin.last n) = 0 := coeff_eq_zero_of_natDegree_lt hd
      have h₂ : d (Fin.last n) = 1 := by simp [d]
      rw [h₁, h₂, zero_mul, one_mul]
      exact ⟨le_rfl, fun _ ↦ K.coeff_pos ha (Fin.last n)⟩
  obtain ⟨δ, hδ, he⟩ := K.correction v d hh
  refine ⟨δ, hδ, fun e hp he' ↦ ?_⟩
  have h := K.solution_of_rows hs _ (along_segment v d (fun r hr ↦ (hh r hr).1) hδ he hp he')
  have ht : numeratorPoly (v + e • d) = b + C e * X^n := by
    have hdeg : (b + C e * X^n).natDegree ≤ n :=
      (natDegree_add_le ..).trans (max_le hd.le (natDegree_C_mul_X_pow_le ..))
    conv_rhs => rw [← numeratorPoly_eq_of_degree hdeg]
    congr 1
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, d, coeff_add, coeff_C_mul]
  rwa [ht] at h

end SPR.General.WideBoxes.RawBox
