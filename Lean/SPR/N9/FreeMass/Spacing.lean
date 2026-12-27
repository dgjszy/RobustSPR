import SPR.N9.FreeMass.Debit

/-!
# Eliminating the last two coefficients in a nonnegative combination
-/

noncomputable section
namespace SPR.N9.Width115.Axis
open Polynomial
variable (D : Axis)

theorem slack_pos : 0 < D.span * (D.α + D.i + D.k) - D.mass := by
  have ha := D.ap
  have hi := ha.trans D.ai
  have hk := hi.trans D.ik
  have hn := hk.trans (D.kg.trans (D.gd.trans D.dn))
  unfold span mass
  ring_nf
  positivity

theorem spacing : D.mass * (D.n - D.δ - D.opening) < D.span * D.accountGap := by
  apply lt_of_mul_lt_mul_left _ D.gp.le
  rw [mul_left_comm, D.excess_eq, mul_left_comm D.g]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left D.price_lt D.span_pos)
  have hh := mul_nonneg (D.width.coeff 3) D.slack_pos.le
  have hh' := mul_nonneg (D.width.coeff 2) D.span_pos.le
  change _ ≤ D.span * (D.E.coeff 2 + D.E.coeff 3 * (D.α + D.i + D.k) + D.E.coeff 4 * D.mass)
  linarith only [hh,hh']

theorem bill_pos : 0 < D.accountGap := by
  apply pos_of_mul_pos_right (D.price_nonneg.trans_lt D.price_lt) D.gp.le

/-- The shift is arbitrary up to the second inner root. This permits using
the first actual contact directly, including when the original origin is moved. -/
theorem shift_span {z : ℝ} (hz : 0 ≤ z) (hi : z < D.i) :
    D.span * ((D.k - z) ^ 2 + (D.k - z) * (D.i - z) + (D.i - z) ^ 2) ≤
      (D.n - z + (D.k - z) + (D.i - z)) * D.mass := by
  have ha := D.ap
  have h₁ := sub_pos.mpr hi
  have h₂ := sub_pos.mpr D.ik
  have h₃ := sub_pos.mpr (D.kg.trans (D.gd.trans D.dn))
  generalize hx : D.i - z = x at *
  generalize hy : D.k - D.i = y at *
  generalize hw : D.n - D.k = w at *
  unfold span mass
  rw [show D.n = z + x + y + w by linarith only [hx,hy,hw],
    show D.k = z + x + y by linarith only [hx,hy],show D.i = z + x by linarith only [hx]]
  rw [← sub_nonneg]
  ring_nf
  positivity


end SPR.N9.Width115.Axis
end
