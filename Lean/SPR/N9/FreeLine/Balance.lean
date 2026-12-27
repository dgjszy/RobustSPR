import SPR.N9.FreeLine.Slope

/-!
# Two constraints with the same terminal adjustment and the same tilt
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

def paid := (1 + V.gain) * V.floor
def bonus := V.mass + V.θ * (V.C - V.m - V.b)
def reduced := V.floor * (1 / (1 + V.fee)) * (1 / (1 - V.D))
def burden := V.paid * (1 - V.w)+
  (1 + V.gain * (1 - V.w)) * V.reduced * V.bonus * (1 - V.m * V.R)
def line := V.S + V.adjusted * (V.L - V.S)

theorem paid_pos : 0 < V.paid := mul_pos (add_pos one_pos V.gain_pos) V.floor_pos
theorem bonus_eq : V.bonus = V.mass * V.src.payFactor := V.src.payFactor_eq.symm
theorem bonus_pos : 0 < V.bonus := V.bonus_eq.symm ▸ mul_pos V.mass_pos V.src.payFactor_pos

theorem reduced_pos : 0 < V.reduced :=
  mul_pos (mul_pos V.floor_pos (one_div_pos.mpr (add_pos one_pos V.fee_pos)))
    (one_div_pos.mpr (sub_pos.mpr V.Do))

theorem charge_pos : 0 < 1 + V.gain * (1 - V.w) :=
  add_pos one_pos (mul_pos V.gain_pos (sub_pos.mpr V.wo))

theorem paid_lt : V.paid < V.src.vFactor * V.src.vPrice := by
  have h := mul_lt_mul_of_pos_left V.src.floor_fifth
    (add_pos one_pos V.src.chordLengthRatio_pos)
  rw [V.src.vFactor_eq,mul_assoc]
  exact h.trans (lt_mul_of_one_lt_left (V.paid_pos.trans h) V.src.payFactor_gt)

theorem reduced_lt : V.reduced * V.mass < V.src.thirdCoeff := by
  refine lt_of_eq_of_lt ?_ V.floor_six
  unfold reduced
  ring

theorem burden_lt :
    V.burden < V.src.lifted.pivot := by
  have hp := mul_pos V.src.payFactor_pos V.charge_pos
  have h₁ := mul_lt_mul_of_pos_right V.paid_lt (sub_pos.mpr V.wo)
  have h₂ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left V.reduced_lt hp)
    (sub_pos.mpr V.mR)
  have he : V.src.kDue = V.src.thirdCoeff * (1 - V.m * V.R) := by
    have hh : V.src.sixthTilt + V.m * V.R = 1 := V.src.shared_tilt
    rw [show 1 - V.m * V.R = V.src.sixthTilt by linarith only [hh]]
    unfold kDue thirdCoeff
    ring
  refine lt_trans ?_ V.src.boosted_six
  rw [V.src.kFactor_eq,he,burden,V.bonus_eq]
  change _ < V.src.vFactor * V.src.vPrice * (1 - V.w)+
    V.src.payFactor * (1 + V.gain * (1 - V.w)) * (V.src.thirdCoeff * (1 - V.m * V.R))
  linarith only [h₁,h₂]

theorem line_eq : V.line = V.src.lifted.offset * V.S := by
  change V.S + V.src.lifted.d * V.S * (V.L - V.S) = (1 + V.src.lifted.d * (V.L - V.S)) * V.S
  ring

theorem sixth :
    V.S * V.burden < (1 - V.C * V.S) * V.line + V.C * V.S * (V.L - V.T) := by
  rw [V.line_eq]
  have h : V.burden < (1 - V.C * V.S) * V.src.lifted.offset + V.C * (V.L - V.T) := V.burden_lt
  linarith only [mul_lt_mul_of_pos_left h V.sp]

theorem seventh (h : V.adjusted ≤ V.g) :
    V.S * V.paid * V.m + V.g * (1 - V.m + V.r₁) * V.R < V.line := by
  have hb := V.src.boosted_short (le_of_mul_le_mul_right h V.sp)
  have hp : 0 < V.src.lifted.rebate :=
    mul_pos (sub_pos.mpr V.src.lifted_lt) (sub_pos.mpr V.src.lifted.co)
  have he : V.src.vFactor * V.src.vPrice * V.m+
      V.src.yFee * (1 - V.m + V.r₁) * V.R < V.src.lifted.offset := by
    rw [V.src.yWidth_eq] at hb
    exact hb.trans (sub_lt_self _ hp)
  rw [V.line_eq,g]
  linarith only [mul_lt_mul_of_pos_left he V.sp,
    mul_lt_mul_of_pos_right V.paid_lt (mul_pos V.sp V.mp)]


end SPR.N9.FreeUnit.Chart
end
