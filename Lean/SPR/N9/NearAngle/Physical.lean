import SPR.N9.NearTable.Two
import SPR.N9.Room115.Joint

/-!
# Two ordinary even-width differences in normalized coordinates
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open Width115

theorem raw_α : V.α = V.unit * (V.EA.α - V.raw) := V.map _
theorem raw_i_eq : V.i = V.unit * (V.EA.i - V.raw) := V.map _

theorem product_scaled : V.T₀ = V.unit ^ 2 * V.EA.prod := by
  change (V.coord (V.EA.ρ - V.C.zero) - V.coord (V.EA.α - V.C.zero))*
    (V.coord (V.EA.π - V.C.zero) - V.coord (V.EA.α - V.C.zero)) = _
  rw [map,map,map,Axis.prod]
  ring

theorem open_pos : 0 < V.γ - V.Y - V.β := by
  rw [V.γ_eq,V.Y_eq,V.beta_eq]
  linarith only [mul_pos V.up (sub_pos.mpr V.EA.room)]

theorem gap_budget :
    V.β * ((V.γ - V.α) * (V.γ - V.i)) ≤
      (V.γ - V.Y - V.β) * (V.δ - V.Y) * (V.γ - V.α + (V.δ - V.i)) := by
  have h := V.EA.space
  rw [div_le_iff₀ V.EA.divisor_pos] at h
  rw [V.beta_eq,V.γ_eq,V.Y_eq,V.δ_eq,V.raw_α,V.raw_i_eq]
  unfold Axis.divisor Axis.opening Axis.sumGap Axis.before at h
  have hu := V.up
  linear_combination V.unit ^ 3 * h

theorem product_budget :
    V.T₀*(V.γ - V.α + (V.δ - V.i)) ≤ V.β * (V.γ - V.i) * (V.δ - V.i) := by
  have h := V.EA.initial_nonneg
  rw [Axis.initial_eq] at h
  replace h := nonneg_of_mul_nonneg_right h V.EA.gp
  rw [V.product_scaled,V.beta_eq,V.γ_eq,V.raw_α,V.δ_eq,V.raw_i_eq]
  unfold Axis.rest Axis.sumGap Axis.before at h
  have hu := V.up
  linear_combination V.unit ^ 3 * h

end SPR.N9.FreeRate.View
end
