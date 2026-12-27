import SPR.Segment.Synthesis

/-!
# Hurwitz segments of arbitrary positive order
-/

namespace SPR.Segment.Direct

/-- For every positive order, a strictly Hurwitz segment of two real monic
polynomials of that order admits one real numerator of exactly the same order,
strictly positive real for every segment member at every real frequency. -/
theorem robustSPR : ∀ (n : ℕ), 1 ≤ n → ∀ a₀ a₁ : Polynomial ℝ,
    a₀.Monic → a₁.Monic → a₀.natDegree = n → a₁.natDegree = n →
    SPR.Segment.Stable a₀ a₁ →
    ∃ b : Polynomial ℝ, b.natDegree = n ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, SPR.Segment.FrequencySPR (SPR.Segment.blend a₀ a₁ θ) b :=
  SPR.Segment.robustSPR

end SPR.Segment.Direct
