import SPR.N8.ShiftLong11.First
import SPR.N8.ShiftLong11.Second

/-!
# The gain lower bound with the same far - pole factor at both contacts
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem gross :
    R.common * ((R.Y - R.v) * (R.h - R.v) + R.v * (R.β * (R.N / R.O * (-R.line 1)) * (R.h - 1))) <
      R.m * R.β * R.h * R.Y := by
  have h₁ := mul_lt_mul_of_pos (mul_lt_mul_of_pos_right D.fifth (sub_pos.mpr D.H.vh))
    D.pole_v (mul_pos (sub_pos.mpr D.H.vY) (sub_pos.mpr D.H.vh)) (D.common_pos.trans D.pole_v)
  have hp := div_pos (mul_pos (div_pos D.H.Cp D.H.δp)
    (mul_pos (sub_pos.mpr D.H.A1) (mul_pos D.H.Np (D.H.bpos one_pos)))) D.H.zp
  have h₂ := mul_lt_mul_of_pos_left D.pole_x (mul_pos (hp.trans D.sixth) (sub_pos.mpr D.H.h1))
  linarith only [h₁, mul_lt_mul_of_pos_left h₂ D.H.vp, D.H.balance]

theorem net :
    R.common * (R.h - R.v + R.v * (R.h - 1) * R.tA) < R.β * R.h := by
  have ha := mul_lt_mul_of_pos_left D.sixth_paid
    (mul_pos (mul_pos D.common_pos D.H.vp) (sub_pos.mpr D.H.h1))
  have hb := mul_lt_mul_of_pos_left (show R.β < R.common by linarith only [D.low, D.common_gt])
    (mul_pos (mul_pos D.H.mp D.H.hp) (sub_pos.mpr D.H.Y1))
  apply lt_of_mul_lt_mul_left _ D.H.mp.le
  have hg := D.gross
  unfold Frame.m at ha hb hg ⊢
  linarith only [ha, hb, hg]

/-- The substitute for h−1 can be negative. Only the positive factor
v (1 + tA) multiplies the comparison between h and its lower bound. -/
theorem lower_h {x : ℝ} (hx : 0 < x) (hh : R.n - R.h ≤ x * (R.h - R.v)) :
    R.common * (R.E + R.v * R.tA * (R.z - R.m * x)) < R.β * (R.n + R.v * x) := by
  have ha := mul_lt_mul_of_pos_right D.net (add_pos D.H.np (mul_pos D.H.vp hx))
  have hb := mul_le_mul_of_nonneg_left hh
    (mul_pos (mul_pos D.common_pos D.H.vp) (add_pos one_pos D.H.tA_pos)).le
  apply lt_of_mul_lt_mul_right _ D.H.hp.le
  unfold Frame.E Frame.z Frame.m
  linarith only [ha, hb]

end Tilt

end
end SPR.N8.Tail33
