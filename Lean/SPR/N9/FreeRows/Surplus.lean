import SPR.N9.FreeRate.Tail

/-!
# The fourth coefficient pays the same translated surplus as the third
-/

noncomputable section
namespace SPR.N9.FreeRows

open Width115
variable (D : Axis) {x : ℝ}

private theorem allowance_bound (hx : 0 ≤ x) (hi : x ≤ D.i) :
    3 * x^2 * (D.p * (D.n - x) - D.g * (D.δ - x + D.opening)) ≤ (2 * x + D.k) * D.allowance x := by
  have e : D.p * (D.n - x) - D.g * (D.δ - x + D.opening) =
      D.E.coeff 3 + (D.α + D.i + D.k + x) * D.E.coeff 4 := by
    linear_combination D.third_eq + (x - D.δ) * D.top_eq
  have hk := (D.ap.trans D.ai).trans D.ik
  have ha := D.ap
  have h₂ := D.width.coeff 2
  have h₃ := D.width.coeff 3
  have h₄ := D.width.coeff 4
  rw [e,Axis.allowance,← sub_nonneg]
  obtain ⟨a,ha',hrep⟩ : ∃ a, 0 ≤ a ∧ D.i = x + a :=
    ⟨D.i - x,sub_nonneg.mpr hi,by ring⟩
  rw [hrep]
  ring_nf
  positivity

/-- This form only keeps the cost needed for the two - pole estimate. -/
theorem surplus_bound (hx : 0 ≤ x) (hi : x ≤ D.i) :
    3 * x^2 * (D.p * (D.n - x) - D.g * (D.δ - x + (D.γ - D.k))) <
      (2 * x + D.k) * (D.g * ((D.γ - x) * (D.δ - x)) - D.p * ((D.k - x) * (D.n - x))) := by
  have h := allowance_bound D hx hi
  rw [← D.account_all,Axis.surplus,Axis.opening] at h
  have hk := (D.ap.trans D.ai).trans D.ik
  have hg := D.gp
  have ha := D.gap_pos
  have hr := D.rest_pos
  have hd := sub_pos.mpr (hi.trans_lt D.id')
  have e : 0 < 3 * x^2 * D.g * D.gap + (2 * x + D.k) * D.g * (D.rest + D.gap * (D.δ - x)) := by positivity
  linarith only [e,h]


end SPR.N9.FreeRows
end
