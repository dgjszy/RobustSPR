import SPR.N8.Turn11.Terms
import SPR.N8.Turn11.Reading

/-!
# The fifth and sixth prices with the adjusted scale
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

variable {a : ℝ} (ha : 0 < a) (h : a * (D.scale * D.cost) ≤ 1)

include h in
theorem factor_first {t : ℝ} (hu : 1 < R.U t) :
    a * (R.q - R.A) / (R.q - R.i) ≤ R.χ t / D.divisor := by
  rw [le_div_iff₀ D.divisor_pos, Frame.χ, divisor]
  unfold cost at h
  convert div_le_div_of_nonneg_right (h.trans hu.le) D.H.βp.le using 1
  ring

include ha h

theorem price_v : a * (R.Y - R.v) < D.test.V := by
  change _ < D.test.J R.v
  rw [D.test_eq, D.H.atV]
  convert D.H.scaled_v ha (D.factor_first h D.uv) using 1
  ring

theorem price_x :
    a * ((1 - R.A) * R.b 1 * ((R.O - 1) / R.z)) < D.test.X := by
  change _ < -D.test.J 1
  rw [D.test_eq, ← neg_div, D.H.atX]
  convert D.H.scaled_x ha (D.factor_first h D.ux) using 1
  ring

theorem v_m : a * R.m ≤ D.test.V :=
  (mul_lt_mul_of_pos_left (sub_lt_sub_right D.H.Y1 R.v) ha).le.trans (D.price_v ha h).le

theorem vx : (a + a * R.tA) * R.m ≤ D.test.V + D.test.X := by
  have he := mul_lt_mul_of_pos_left D.H.sum_price ha
  unfold Frame.m at *
  linarith only [he, D.price_v ha h, D.price_x ha h]

theorem x_positive : 0 < D.test.e - 1 + D.test.X := by
  have hp := mul_pos ha (mul_pos (mul_pos (sub_pos.mpr D.H.A1) (D.H.bpos one_pos))
    (div_pos (sub_pos.mpr D.H.O1) D.H.zp))
  exact add_pos (sub_pos.mpr (D.H.γ1.trans_le D.γ_intercept)) (hp.trans (D.price_x ha h))

end Tilt

end
end SPR.N8.Tail33
