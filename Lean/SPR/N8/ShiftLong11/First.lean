import SPR.N8.ShiftLong11.Secant
import SPR.N8.ShiftLong11.Balance

/-!
# Removing the common factor from the fifth contact
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem pole_v : R.common < R.poleRatio R.v := by
  apply D.pole_p.trans
  rw [Frame.poleRatio, div_lt_div_iff₀ (mul_pos D.H.lp (sub_pos.mpr D.H.vp'))
    (mul_pos D.H.lp (sub_pos.mpr D.H.vj))]
  linarith only [mul_pos (mul_pos D.H.lp (sub_pos.mpr D.H.vl))
    (mul_pos D.H.vp (sub_pos.mpr D.H.jp))]

theorem pole_x : R.common < R.poleRatio 1 := by
  apply D.pole_v.trans
  rw [Frame.poleRatio, Frame.poleRatio, div_lt_div_iff₀
    (mul_pos D.H.lp (sub_pos.mpr D.H.vj)) (mul_pos D.H.lp (sub_pos.mpr D.H.j1))]
  linarith only [mul_pos (mul_pos D.H.jpos D.H.lp)
    (mul_pos (sub_pos.mpr D.H.v1) (sub_pos.mpr D.H.jl))]

theorem fifth :
    R.Y - R.v < R.β * (R.N / R.O * R.line R.v) := by
  have hv := sub_pos.mpr D.H.vY
  have h₀ : 1 < (R.v - R.i) / (R.v - R.A) :=
    (one_lt_div (sub_pos.mpr D.H.Av)).mpr (sub_lt_sub_left D.H.iA _)
  have h₁ : 1 < R.U R.v * ((R.v - R.i) / (R.v - R.A)) := D.uv.trans
    (lt_mul_of_one_lt_right (one_pos.trans D.uv) h₀)
  have h₂ : R.O / R.N < (R.O - R.v) / (R.N - R.v) := by
    rw [div_lt_div_iff₀ D.H.Np (sub_pos.mpr D.H.vN)]
    linarith only [mul_pos D.H.vp (sub_pos.mpr (D.H.Nd.trans D.H.dO))]
  have h₃ := mul_lt_mul_of_pos (lt_mul_of_one_lt_left hv h₁) h₂ hv
    (div_pos (sub_pos.mpr D.H.vO) (sub_pos.mpr D.H.vN))
  rw [D.H.atV, Frame.χ]
  have hp := D.H.βp
  have hn := D.H.Np
  have ho := D.H.Op
  convert mul_lt_mul_of_pos_left h₃ (div_pos hn ho) using 1 <;> field_simp

end Tilt

end
end SPR.N8.Tail33
