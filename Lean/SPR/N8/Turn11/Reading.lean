import SPR.N8.Turn11.Test
import SPR.N8.Turn11.Seventh

/-!
# Loss at the seventh reading after adjusting the line
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem factor_y : (1 - 2 * D.ε) * D.divisor ≤ R.χ R.y * R.f R.y := by
  have h := mul_le_mul D.atY (D.H.f_antitone D.H.Ay D.H.yq).le
    D.H.fq.le (one_pos.trans D.uy).le
  rw [divisor, Frame.χ]
  convert div_le_div_of_nonneg_right h D.H.βp.le using 1 <;> ring

theorem price_y :
    (1 - 2 * D.ε) * (R.priceY * (R.p - R.y)) < D.test.J R.y := by
  have h := mul_lt_mul_of_pos_left (D.H.scaled_y le_rfl)
    (by linarith only [D.e16] : 0 < 1 - 2 * D.ε)
  have hp := mul_pos (mul_pos (mul_pos (D.H.bpos D.H.yp)
    (div_pos (sub_pos.mpr D.H.Ay) (sub_pos.mpr D.H.ky)))
    (div_pos (sub_pos.mpr D.H.γy) (sub_pos.mpr D.H.ny))) (sub_pos.mpr D.H.yδ)
  apply h.trans_le
  rw [D.test_eq, le_div_iff₀ D.divisor_pos, D.H.atY]
  linarith only [mul_le_mul_of_nonneg_right D.factor_y hp.le]

theorem shift_y : D.test.e - R.y ≤ D.ε * (R.p - R.y) := by
  rw [D.test_e, intercept]
  linarith only [mul_pos (sub_pos.mpr D.fraction_lt) (sub_pos.mpr D.H.γy),
    mul_le_mul_of_nonneg_right D.fraction_limit (sub_pos.mpr D.H.yp').le]

theorem read_y {u : ℝ} (hu : u ≤ 1 - (2 + R.δ / R.n) * D.ε) :
    u * R.priceY ≤ (R.y - D.test.e + D.test.J R.y) / (R.p - R.y) := by
  have h₁ : 1 ≤ R.δ / R.n * R.priceY := by
    rw [div_mul_eq_mul_div, le_div_iff₀ D.H.np]
    linarith only [(div_lt_iff₀ D.H.δp).mp D.H.seventh_floor]
  have h₂ : u * R.priceY ≤ (1 - 2 * D.ε) * R.priceY - D.ε := by
    linarith only [mul_le_mul_of_nonneg_left h₁ D.ep.le,
      mul_le_mul_of_nonneg_right hu D.H.priceY_pos.le]
  rw [le_div_iff₀ (sub_pos.mpr D.H.yp')]
  linarith only [D.price_y, D.shift_y, mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr D.H.yp').le]

end Tilt

end
end SPR.N8.Tail33
