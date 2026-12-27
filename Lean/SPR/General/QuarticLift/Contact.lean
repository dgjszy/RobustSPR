import SPR.General.Lift.Block

/-!
# Two boundary contacts force a lower bound on the slope
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- Pairing remaining at a positive rescaled squared frequency. -/
def face (A B R P Z r T v u : ℝ) : ℝ :=
  (Z - u * T) * (B - u) - (r - u * v) * (A - R * u + P * u ^ 2)

variable {A B P L U Z r T v : ℝ}

private theorem contact (hb : 0 < B)
    (hh : ∀ u : ℝ, 0 < u → 0 ≤ face (P * B * U) B (P * (B + U)) P Z r T v u) :
    Z - B * T = (r - B * v) * P * (U - B) := by
  let f := face (P * B * U) B (P * (B + U)) P Z r T v
  have hm : IsLocalMin f B := by
    filter_upwards [lt_mem_nhds hb] with u hu
    change f B ≤ f u
    have hz : f B = 0 := by unfold f face; ring
    rw [hz]
    exact hh u hu
  have hd : HasDerivAt f ((r - B * v) * P * (U - B) - (Z - B * T)) B := by
    unfold f face
    convert ((((hasDerivAt_id' B).mul_const T).const_sub Z).mul
      ((hasDerivAt_id' B).const_sub B)).sub
      ((((hasDerivAt_id' B).mul_const v).const_sub r).mul
        ((((hasDerivAt_id' B).const_mul (P * (B + U))).const_sub (P * B * U)).add
          (((hasDerivAt_id' B).pow 2).const_mul P))) using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  exact (sub_eq_zero.mp (hm.hasDerivAt_eq_zero hd)).symm

/-- At both ends of a genuinely moving leading interval the scaled
test has a double root. Their two tangencies determine both Z and T. -/
theorem contacts (hl : 0 < L) (hu : L < U)
    (h : ∀ B, B = L ∨ B = U → ∀ u : ℝ, 0 < u →
      0 ≤ face (P * L * U) B (P * (L + U)) P Z r T v u) :
    Z = P * ((L + U) * r - 2 * L * U * v) ∧ T = P * (2 * r - (L + U) * v) := by
  have h₁ := contact hl (h L (.inl rfl))
  have h₂ : Z - U * T = (r - U * v) * P * (L - U) := by
    apply contact (hl.trans hu)
    rw [mul_right_comm P U L, add_comm U L]
    exact h U (.inr rfl)
  have ht : T = P * (2 * r - (L + U) * v) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hu.ne')
    linear_combination h₁ - h₂
  exact ⟨by linear_combination h₁ + L * ht, ht⟩

end
end SPR.General.QuarticLift
