import SPR.N9.Shift.Origin
import SPR.N9.Shift.Inverted

/-!
# The fixed coefficient of the two one-ended charts

The original box need not have full width. The strict lengths used here
refer to the full-width realization supplied by the first-loss reduction.
The monic coefficient removes opposite ends in the two orientations.
-/
namespace SPR.N9.FourValues
noncomputable section
open Polynomial Shift SPR.General SPR.General.Loss

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {D : Data}

/-- No coefficient at an interior index has been lost. -/
structure MonicChart (D : Data) (rev : Bool) : Prop where
  missing : (D.W (!rev)).coeff (if rev then 0 else 4) = 0
  lengths : ∀ e k, k ≤ 4 → e ≠ (!rev) ∨ k ≠ (if rev then 0 else 4) →
    0 < (D.W e).coeff k

theorem length_pos (h : ∀ i, K.lower i < K.upper i) (e : Bool) (i : ℕ)
    (hi : 2 * i + e.toNat < 9) : 0 < (width K e).coeff i := by
  rw [width_coeff,dif_pos hi]
  exact sub_pos.mpr (h _)

theorem top (K : Box 9) : (width K true).coeff 4 = 0 := by
  rw [width_coeff,dif_neg (by decide)]

theorem straight (R : Realization K b d) (h : ∀ i, K.lower i < K.upper i) (f : ℝ[X]) :
    MonicChart (origin R f) false := by
  refine ⟨top K,?_⟩
  intro e k hk he
  apply length_pos h e k
  cases e <;> simp at he ⊢ <;> omega

theorem reversed (R : Realization K b d) (h : ∀ i, K.lower i < K.upper i) :
    MonicChart (invert R) true := by
  constructor
  · rw [invert_width,coeff_reflect,revAt_le (by decide)]
    exact top K
  intro e k hk he
  rw [invert_width,coeff_reflect,revAt_le hk]
  apply length_pos h
  cases e <;> simp at he ⊢ <;> omega

end
end SPR.N9.FourValues
