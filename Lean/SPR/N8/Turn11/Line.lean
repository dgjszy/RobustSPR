import SPR.N8.Tilt11.Loss

/-!
# A line through the last reading with the required slope
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

/-- Nonnegative part of the p to q divided difference. -/
def turn := max 0 (D.slope R.p)

/-- Adjusted leading coefficient of the comparison line. -/
def scale := R.U R.q + (R.p - R.γ) * D.turn

/-- Fraction of the distance to p taken up by the intercept. -/
def fraction := (R.q - R.γ) * D.turn / D.scale

def intercept := R.γ + D.fraction * (R.p - R.γ)

theorem turn_nn : 0 ≤ D.turn := le_max_left _ _
theorem cγ : D.c < R.γ := D.ci.trans D.H.iγ
theorem cp' : D.c < R.p := D.cγ.trans D.H.γpt

theorem scale_gt : 1 < D.scale := D.uq.trans_le
  (le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr D.H.γpt).le D.turn_nn))
theorem scale_pos : 0 < D.scale := one_pos.trans D.scale_gt

theorem fraction_eq : D.fraction * D.scale = (R.q - R.γ) * D.turn :=
  div_mul_cancel₀ _ D.scale_pos.ne'

theorem fraction_nn : 0 ≤ D.fraction :=
  div_nonneg (mul_nonneg (sub_pos.mpr D.H.γq).le D.turn_nn) D.scale_pos.le

theorem turn_limit : D.turn ≤ D.ε / (R.q - D.c) :=
  max_le (div_pos D.ep (sub_pos.mpr D.cq)).le (D.slope_limit D.H.npt.le D.H.pq).le

theorem fraction_limit : D.fraction ≤ D.ε := by
  rw [fraction, div_le_iff₀ D.scale_pos]
  have h := (le_div_iff₀ (sub_pos.mpr D.cq)).mp D.turn_limit
  linarith only [h, mul_nonneg (sub_pos.mpr D.cγ).le D.turn_nn,
    mul_pos D.ep (sub_pos.mpr D.scale_gt)]

theorem fraction_lt : D.fraction < 1 := by linarith only [D.fraction_limit, D.e16]

theorem γ_intercept : R.γ ≤ D.intercept :=
  le_add_of_nonneg_right (mul_nonneg D.fraction_nn (sub_pos.mpr D.H.γpt).le)

theorem intercept_lt : D.intercept < R.p := by
  unfold intercept
  linarith only [mul_lt_mul_of_pos_right D.fraction_lt (sub_pos.mpr D.H.γpt)]

theorem intercept_shift : D.intercept ≤ R.n + D.ε * R.D := by
  unfold intercept
  have hp := mul_le_mul_of_nonneg_left D.H.PD.le D.fraction_nn
  unfold Frame.P at hp
  linarith only [hp, mul_le_mul_of_nonneg_right D.fraction_limit D.H.Dp.le,
    mul_pos (sub_pos.mpr D.fraction_lt) (sub_pos.mpr D.H.gn)]

end Tilt

end
end SPR.N8.Tail33
