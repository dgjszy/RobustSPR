import SPR.N9.FreeDomain.Slope

/-!
# Identifying the masses and the pole distance in the normalized chart
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open FreeTable FreeDomain SPR.N8.Intersection
variable {V : View} (H : V.Choice)

theorem Choice.charge :
    H.model.C / H.model.D * V.z * V.width = H.model.E * V.discountY H.T := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff H.model.dp.ne']
  exact V.fee_eq H.T

theorem Choice.nu_eq : H.model.ν * V.z = V.intensity H.T := by
  have he : H.model.E = V.E := by change V.n - V.v = V.n - 1 + (1 - V.v); ring
  have hf : H.model.C * V.z = H.model.E * (1 - V.b) * V.discountY H.T := by
    apply mul_right_cancel₀ V.width_pos.ne'
    rw [show H.model.C * V.z * V.width = H.model.E * V.discountY H.T * H.model.D
      from V.fee_eq H.T]
    have hd : H.model.D = V.width - V.z := by change V.δ - V.n = V.δ - 1 - (V.n - 1); ring
    rw [hd]
    linear_combination -H.model.E * V.discountY H.T * V.bz
  rw [Model.ν,div_mul_eq_mul_div,div_eq_iff H.model.ep.ne',intensity,he]
  rw [he] at hf
  rw [add_mul,add_mul,hf,show V.E * (1 - V.b) * V.discountY H.T =
    (1 - V.b) * V.discountY H.T * V.E by ring]
  congr 1
  change (1 - 1 / V.n) * V.z = _
  have hn := V.n_pos
  have hp := V.ep'
  field_simp

theorem Choice.position {r K : ℝ}
    (h : (H.X * V.z - V.b * V.a) * K = r * (H.X * V.z + V.intensity H.T * (1 - V.b * V.a))) :
    H.model.g * K = V.z * r := by
  let M := H.model
  have hl : M.Z + M.L = V.l - 1 := by change V.n - 1 + (V.l - V.n) = V.l - 1; ring
  have ha : V.b * V.a * (M.Z + M.L) = V.z := hl.symm ▸ V.ba_span
  have h₁ : (M.X * (M.Z + M.L) - M.V) * V.z = (H.X * V.z - V.b * V.a) * (M.Z + M.L) := by
    change (H.X * (M.Z + M.L) - 1) * V.z = _
    linear_combination ha
  have h₂ : (M.X * (M.Z + M.L) + M.ν * M.L) * V.z =
      (H.X * V.z + V.intensity H.T * (1 - V.b * V.a)) * (M.Z + M.L) := by
    rw [← H.nu_eq]
    change (H.X * (V.z + M.L) + M.ν * M.L) * V.z =
      (H.X * V.z + M.ν * V.z * (1 - V.b * V.a)) * (V.z + M.L)
    change V.b * V.a * (V.z + M.L) = V.z at ha
    linear_combination M.ν * V.z * ha
  rw [Model.g,div_mul_eq_mul_div,div_eq_iff M.den.ne',Model.gap]
  change V.z * (M.X * (M.Z + M.L) - M.V) * K = V.z * r * (M.X * (M.Z + M.L) + M.ν * M.L)
  rw [mul_assoc V.z,mul_assoc V.z r]
  apply congrArg (V.z * ·)
  apply mul_right_cancel₀ V.z_pos.ne'
  linear_combination K * h₁ - r * h₂ + (M.Z + M.L) * h

end SPR.N9.FreeRate.View
end
