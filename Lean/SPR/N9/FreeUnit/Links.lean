import SPR.N9.FreeUnit.Order

/-!
# Exact relations between the normalized coordinates
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

theorem q_eq : V.q = 1 + V.Q := by
  rw [← sub_eq_iff_eq_add',q,← V.fifth,V.dist]
  rfl

theorem n_eq : V.n = 1 + V.E := by
  rw [← sub_eq_iff_eq_add',n,← V.fifth,V.dist]
  rfl

theorem k_eq : V.k = 1 + V.K := by
  rw [← sub_eq_iff_eq_add',k,← V.fifth,V.dist]
  rfl

theorem a_eq : V.a = 1 - V.i := by
  rw [i,← V.fifth,V.dist]
  rfl

theorem κ_eq : V.κ = V.k - V.A := (V.dist _ _).symm

theorem w_eq : V.w = V.T * V.m := rfl
theorem TQ : V.T * V.Q = V.E := by
  unfold Q E
  rw [← mul_div_assoc]
  exact congrArg (· / V.unit) (div_mul_cancel₀ _ (sub_pos.mpr V.src.vq).ne')

theorem mE : V.m * V.E = V.K := by
  unfold E K
  rw [← mul_div_assoc]
  exact congrArg (· / V.unit) (div_mul_cancel₀ _ V.src.lateUnit_pos.ne')

theorem wQ : V.w * V.Q = V.K := by rw [V.w_eq,mul_comm V.T,mul_assoc,V.TQ,V.mE]

theorem bE : V.b * V.E = V.β := by
  unfold E β
  rw [← mul_div_assoc]
  exact congrArg (· / V.unit) (div_mul_cancel₀ _ V.src.lateUnit_pos.ne')

theorem Dκ : V.D * V.κ = 1 - V.A := by
  rw [A,← V.fifth,V.dist,κ,← mul_div_assoc]
  exact congrArg (· / V.unit) (div_mul_cancel₀ _ (sub_pos.mpr V.src.Kk).ne')

theorem κK : (1 - V.D) * V.κ = V.K := by
  rw [sub_mul,V.Dκ,one_mul,V.κ_eq,V.k_eq]
  ring

theorem room_eq : V.r₁*V.E = V.κ - V.p₀ := by
  rw [E,κ,p₀,← mul_div_assoc,← sub_div,r₁,V.src.roomShare_unit]
  rfl

theorem odd_eq : V.p₀ = V.ξ - V.η - V.ω := by
  rw [ξ,η,V.dist,ω,← sub_div]
  rfl

theorem even_eq : V.β = V.i - V.f - V.ρ - V.π := by
  unfold i ρ π loc f β evenGap
  simp only [← sub_div]
  ring

theorem L_eq : V.L = 1 + (1 - V.m) * V.R := V.src.line_L

theorem mR : V.m * V.R < 1 := by
  have he : V.src.sixthTilt + V.m * V.R = 1 := V.src.shared_tilt
  linarith only [he,V.src.sixthTilt_pos]

theorem mL : V.m * V.L < 1 := by
  rw [V.L_eq]
  linarith only [mul_pos (sub_pos.mpr V.mo) (sub_pos.mpr V.mR)]


end SPR.N9.FreeUnit.Chart
end
