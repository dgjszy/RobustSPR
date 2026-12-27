import SPR.N9.FreeInterior.Roots

/-!
# Two prefix inequalities before any loss from the positions of the true roots
-/

noncomputable section
namespace SPR.N9.Width115.Axis
open Polynomial
variable (D : Axis)

theorem initial_product :
    D.prod * (D.γ - D.α + (D.δ - D.i)) ≤ D.gap * (D.γ - D.i) * (D.δ - D.i) := by
  have h := D.initial_nonneg
  rw [D.initial_eq] at h
  replace h := nonneg_of_mul_nonneg_right h D.gp
  unfold rest sumGap before at h
  linarith only [h]

theorem initial_room :
    D.gap * ((D.γ - D.α) * (D.γ - D.i)) ≤
      D.opening * (D.δ - D.k) * (D.γ - D.α + (D.δ - D.i)) := by
  have h := D.space
  rw [div_le_iff₀ D.divisor_pos] at h
  unfold divisor opening sumGap before at h
  unfold opening
  linarith only [h]


end SPR.N9.Width115.Axis
end
