import SPR.N9.FreeNorm.Share

/-!
# Three restrictions on the same normalized displacement
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

theorem ω_ξ : V.ω < V.ξ := div_lt_div_of_pos_right V.src.ωξ V.pos
theorem ω_half : 2 * V.ω < 1 := by
  rw [ω,← mul_div_assoc,div_lt_one V.pos]
  exact V.src.shift_half

theorem ω_cap : V.ω * (1 + V.ξ) < V.ξ := by
  have := V.pos
  unfold ω ξ loc
  field_simp
  have h := V.src.ω_harmonic
  unfold unit
  linarith only [h]

theorem ω_sq : V.ω ^ 2 < V.κ * (1 - V.ω) := by
  have := V.pos
  unfold ω κ
  field_simp
  exact V.src.ω_square

theorem ω_product :
    V.ω ^ 2 * (V.n * (V.n - V.ξ) + V.κ * (V.n - V.ξ + V.k)) <
    V.κ * V.H * (V.k - V.ξ) * (V.n - V.ξ) := by
  rw [ω,κ,V.H_eq,k,n,ξ,V.dist,V.dist,loc,loc]
  have := V.pos
  field_simp
  linarith only [V.src.ω_joint]

theorem u_eq : V.u = (V.src.z - V.src.ω) / (V.src.v - V.src.ω) := by
  have := V.pos
  rw [u,shiftLength,← show V.unit = V.src.v - V.src.z by rfl]
  field_simp

theorem uo : V.u < 1 := by
  rw [V.u_eq,div_lt_one (sub_pos.mpr V.src.ω_v)]
  exact sub_lt_sub_right V.src.zv _

theorem ν_eq : 1 - V.ν = (1 - V.u) / (1 + V.ω * (1 - V.u)) := by
  have := V.pos
  have := V.src.vpos
  have := sub_pos.mpr V.src.ω_v
  have h := add_pos one_pos (mul_pos V.ωp (sub_pos.mpr V.uo))
  rw [eq_div_iff h.ne',V.u_eq,ν,ω]
  field_simp
  unfold unit
  ring

theorem gain_const : (866:ℝ) / 1000 < V.α := V.src.core_constant

theorem shift_eq : V.src.shiftFactor = 1 / (1 + V.ω) := by
  have := V.pos
  have := V.src.origin
  rw [ω,shiftFactor,← show V.unit = V.src.v - V.src.z by rfl]
  field_simp

theorem gain_gap :
    (1 + V.p₀/V.i) / (1 + V.ω) < V.α := by
  rw [div_eq_mul_one_div _ (1 + V.ω),← V.shift_eq,p₀,i,loc,div_div_div_cancel_right₀ V.pos.ne']
  exact V.src.gain_gap

theorem gain_odd : (1 + V.ω * V.ξ) / (1 + V.ω) < V.α := by
  rw [div_eq_mul_one_div _ (1 + V.ω),← V.shift_eq,ω,ξ,loc,div_mul_div_comm]
  have h := V.src.gain_odd
  rw [sq] at h
  exact h

theorem gain_late : V.k * V.n / (V.q * V.i) / (1 + V.ω) < V.α := by
  rw [div_eq_mul_one_div _ (1 + V.ω),← V.shift_eq,← div_mul_div_comm,k,q,n,i,loc,loc,loc,loc,
    div_div_div_cancel_right₀ V.pos.ne',div_div_div_cancel_right₀ V.pos.ne']
  exact V.src.gain_late


end SPR.N9.FreeUnit.Chart
end
