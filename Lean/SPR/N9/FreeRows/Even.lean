import SPR.N9.FreeRows.Rows
import SPR.N9.FreeRows.Surplus

/-!
# Recover both true terminal leading-coefficient bounds
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

abbrev EA := V.C.ok.physical true
abbrev β := V.α + V.i - V.ρ - V.π
abbrev T₀ := (V.ρ - V.α) * (V.π - V.α)
theorem raw_pos : 0 < V.raw := (V.axis.ap.trans V.axis.ai).trans_le V.lower
theorem raw_i : V.raw ≤ V.EA.i := le_sub_iff_add_le.mp V.right
theorem Y_eq : V.Y = V.unit * (V.EA.k - V.raw) := V.map _
theorem γ_eq : V.γ = V.unit * (V.EA.γ - V.raw) := V.map _
theorem δ_eq : V.δ = V.unit * (V.EA.δ - V.raw) := V.map _
theorem O_eq : V.O = V.unit * (V.EA.n - V.raw) := V.map _
theorem τ_le : V.τ ≤ V.unit * V.raw := by
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right V.C.pos.le) V.up.le

theorem beta_eq : V.β = V.unit * V.EA.gap := by
  change V.coord (V.EA.α - V.C.zero) + V.coord (V.EA.i - V.C.zero)-
    V.coord (V.EA.ρ - V.C.zero) - V.coord (V.EA.π - V.C.zero) = _
  rw [map,map,map,map,Width115.Axis.gap]
  ring

theorem beta_pos : 0 < V.β := V.beta_eq.symm ▸ mul_pos V.up V.EA.gap_pos
theorem T_pos : 0 < V.T₀ :=
  mul_pos (sub_pos.mpr (V.αr.trans V.rρ))
    (sub_pos.mpr (V.αr.trans (V.rρ.trans (V.ρη.trans (V.ηξ.trans V.ξπ)))))

theorem scaled_Ω : V.EA.g * V.Ω = V.unit * (V.EA.p * (V.EA.n - V.raw)) := by
  change V.EA.g * (V.EA.p / V.EA.g * V.O) = _
  rw [O_eq]
  have hg := V.EA.gp
  field_simp

theorem δΩ : V.δ < V.Ω := by
  have h := V.EA.late V.raw_pos.le
  have hp : 0 < V.EA.opening := by
    unfold Width115.Axis.opening
    linarith only [V.EA.room]
  apply lt_of_mul_lt_mul_left _ V.EA.gp.le
  rw [V.scaled_Ω,V.δ_eq]
  linarith only [mul_le_mul_of_nonneg_left h V.up.le,mul_pos V.up (mul_pos V.EA.gp hp)]

theorem even_upper : V.Y * V.Ω < V.γ * V.δ := by
  have h := V.EA.strict V.raw_pos.le
  have hp := sub_pos.mpr (V.raw_i.trans_lt V.EA.id')
  apply lt_of_mul_lt_mul_left _ V.EA.gp.le
  rw [mul_left_comm V.EA.g V.Y,V.scaled_Ω,V.δ_eq,V.γ_eq,V.Y_eq]
  have h' : V.EA.p * ((V.EA.k - V.raw) * (V.EA.n - V.raw)) <
      V.EA.g * ((V.EA.γ - V.raw) * (V.EA.δ - V.raw)) := by
    linarith only [h,mul_pos V.EA.gp (mul_pos V.EA.gap_pos hp)]
  convert mul_lt_mul_of_pos_left h' (pow_pos V.up 2) using 1 <;> ring


end SPR.N9.FreeRate.View
end
