import SPR.N9.FreeMass.Spacing

/-!
# Uniform mass estimates with origin at any point before the second root
-/

noncomputable section
namespace SPR.N9.Width115.Axis
open Polynomial
variable (D : Axis)

def squareMass (z : ℝ) := (D.k - z) ^ 2 + (D.k - z) * (D.i - z) + (D.i - z) ^ 2
def three (z : ℝ) := D.n - z + (D.k - z) + (D.i - z)

theorem squareMass_pos {z : ℝ} (hi : z < D.i) : 0 < D.squareMass z := by
  have ha := sub_pos.mpr hi
  have hb := sub_pos.mpr (hi.trans D.ik)
  unfold squareMass
  positivity

theorem mass_le {z : ℝ} (hz : 0 ≤ z) (hi : z < D.i) : D.squareMass z ≤ D.mass := by
  have ha := D.ap
  have hb := sub_pos.mpr hi
  have hc := sub_pos.mpr (hi.trans D.ik)
  unfold squareMass mass
  have hh : D.α ^ 2 + D.α * D.i + D.α * D.k + 3 * z * (D.i - z) +
      3 * z * (D.k - z) + 3 * z ^ 2 ≥ 0 := by
    have := D.ap.trans D.ai
    have := D.ap.trans (D.ai.trans D.ik)
    positivity
  linarith only [hh]

theorem moved_loss {z : ℝ} (hz : 0 ≤ z) (hi : z < D.i) :
    D.squareMass z * (1 - D.p / D.g) < D.accountGap := by
  have ht : D.p / D.g ≤ 1 := (div_le_one D.gp).mpr
    (sub_nonneg.mp (D.top_eq.symm ▸ D.width.coeff 4))
  exact (mul_le_mul_of_nonneg_right (D.mass_le hz hi) (sub_nonneg.mpr ht)).trans_lt D.loss_bound

theorem moved_spacing {z : ℝ} (hz : 0 ≤ z) (hi : z < D.i) :
    D.squareMass z * (D.n - D.δ - D.opening) < D.three z * D.accountGap := by
  have he := mul_lt_mul_of_pos_right D.spacing (D.squareMass_pos hi)
  have hh : D.span * D.squareMass z ≤ D.three z * D.mass := D.shift_span hz hi
  have hs := mul_le_mul_of_nonneg_right hh D.bill_pos.le
  apply lt_of_mul_lt_mul_left _ D.mass_pos.le
  linarith only [he,hs]

theorem late_strength (z : ℝ) :
    D.δ - z + D.opening + (D.α + D.i + D.k + z) * (1 - D.p / D.g) ≤ D.p / D.g * (D.n - z) := by
  apply le_of_mul_le_mul_left _ D.gp
  rw [mul_add,mul_left_comm D.g (D.α + D.i + D.k + z),mul_sub D.g 1, mul_one,
    mul_div_cancel₀ _ D.gp.ne',← mul_assoc D.g (D.p / D.g),mul_div_cancel₀ _ D.gp.ne']
  have h := D.excess_eq
  rw [← D.top_eq] at h
  unfold span at h
  linarith only [D.width.coeff 3,h]


end SPR.N9.Width115.Axis
end
