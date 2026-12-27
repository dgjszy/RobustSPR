import SPR.N8.Tilt11.Slope
import SPR.N8.High33.Shift

/-!
# Two upper estimates for the early numerator
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem z1 : R.z < 1 := by linarith only [D.z_small, D.H.Hp]
theorem n2 : R.n < 2 := by
  have h := D.z1
  unfold Frame.z at h
  linarith only [h]

theorem small_m : R.m < 7 / 10 := by
  have h := D.reserve
  unfold Frame.H at h
  unfold Frame.m
  linarith only [D.H.iv, D.H.Bp, h, D.low]

theorem M_cost : D.M ≤ R.o + R.κ / 2 := by
  have hh := D.H.T_max.trans (mul_le_mul_of_nonneg_right D.reserve.le D.H.kp'.le)
  apply le_of_mul_le_mul_left _ D.H.βp
  linarith only [D.paid, hh]

theorem M_D : D.M ≤ R.D * (R.n - R.i) + R.κ / 2 := by
  have h := D.H.displacement_D
  unfold Frame.z Frame.H at h
  linarith only [D.M_cost, h]

theorem odd_cost : R.o ≤ (R.n - R.i) ^ 2 / (R.n + (R.n - R.i)) := by
  have he := sub_pos.mpr D.gap_pos
  have hn := D.H.np
  have hk : R.K < R.n - R.i := sub_lt_sub D.H.kn D.H.iA
  have hh := D.H.spread.trans (mul_le_mul_of_nonneg_left
    (sub_lt_sub_left D.H.iA R.n).le D.H.Kp.le)
  apply le_trans ((le_div_iff₀ (add_pos hn D.H.Kp)).mpr hh)
  have hp := D.H.Kp
  field_simp
  linarith only [mul_pos hn (sub_pos.mpr hk)]

theorem M_square : D.M ≤ (R.n - R.i) ^ 2 / (R.n + (R.n - R.i)) + R.κ / 2 :=
  D.M_cost.trans (add_le_add_left D.odd_cost _)

theorem M_n : D.M ≤ R.n / 6 + R.κ / 2 := by
  refine D.M_square.trans (add_le_add_left ?_ _)
  rw [div_le_iff₀ (add_pos D.H.np (sub_pos.mpr D.gap_pos))]
  have hp := sub_pos.mpr D.gap_pos
  linarith only [mul_pos (sub_pos.mpr D.gap_half) (by linarith only [D.H.np, hp] :
    0 < R.n + 3 * (R.n - R.i))]

theorem M_max : D.M < 5 / 6 := by
  have hk : R.κ < R.z := by
    rw [Frame.κ, div_lt_iff₀ (add_pos D.H.np D.H.Cp)]
    linarith only [mul_pos D.H.zp D.H.np]
  linarith only [D.M_n, hk, D.n2, D.z1]

end Tilt

end
end SPR.N8.Tail33
