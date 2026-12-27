import SPR.N9.FreeLine.Balance
import SPR.N9.FreeLine.Head
import SPR.N9.FreeLine.Loss

/-!
# The true tilt is constrained by linear inequalities in both directions
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

theorem tilt_bound (h : V.adjusted ≤ V.g) :
    ((V.g - V.adjusted) * (1 - V.m) + V.g * V.r₁) * V.R <
      V.S * (1 - V.m * V.paid) + V.adjusted * (1 - V.S) := by
  have hh := V.seventh h
  rw [line,V.L_eq] at hh
  linarith only [hh]

theorem line_positive : 0 < 1 - V.C * V.S :=
  sub_pos.mpr ((mul_lt_of_lt_one_right V.Cp V.so).trans V.Co)

theorem burden_pos : 0 < V.burden :=
  add_pos (mul_pos V.paid_pos (sub_pos.mpr V.wo))
    (mul_pos (mul_pos (mul_pos V.charge_pos V.reduced_pos) V.bonus_pos)
      (sub_pos.mpr V.mR))

theorem sixth_div :
    V.burden < (1 - V.C * V.S) * (1 + V.adjusted / V.S * (V.L - V.S)) + V.C * (V.L - V.T) := by
  have he : V.adjusted / V.S = V.src.lifted.d := mul_div_cancel_right₀ _ V.sp.ne'
  rw [he]
  exact V.burden_lt

theorem span_eq_T : V.span = 1 - V.T + V.T * (1 - V.S) / V.S := by
  have := V.sp
  unfold span P
  field_simp

theorem cost_seed :
    V.α * V.Q * ((V.E + V.S) / (V.E + V.L)) < V.cost * (V.Q + V.r) := by
  rw [V.cost_exact]
  apply mul_lt_mul_of_pos_left _ (mul_pos V.αp V.Qp)
  apply div_lt_div_of_pos_right _ (add_pos V.Ep V.Lp)
  exact add_lt_add_right ((lt_div_iff₀ V.Jp).mpr ((mul_comm _ _).trans_lt V.JS)) _


end SPR.N9.FreeUnit.Chart
end
