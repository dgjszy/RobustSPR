import SPR.N9.Room115.Advance

/-!
# The same second difference pays both the loss of leading coefficient
and the excess spacing at the last root

No translation of the ordinary coefficients is needed.
-/

noncomputable section
namespace SPR.N9.Width115.Axis
open Polynomial
variable (D : Axis)

def mass := D.α ^ 2 + D.α * D.i + D.i ^ 2 + (D.α + D.i) * D.k + D.k ^ 2
def span := D.α + D.i + D.k + D.n
def accountGap := D.opening * (D.δ - D.k - D.gap)

theorem mass_pos : 0 < D.mass := by
  have ha := D.ap
  have hi := D.ap.trans D.ai
  have hk := hi.trans D.ik
  unfold mass
  positivity

theorem span_pos : 0 < D.span := by
  have ha := D.ap
  have hi := D.ap.trans D.ai
  have hk := hi.trans D.ik
  have hn := hk.trans (D.kg.trans (D.gd.trans D.dn))
  unfold span
  positivity

theorem price_lt : D.allowance D.k < D.g * D.accountGap := by
  rw [D.price_eq, accountGap]
  apply mul_lt_mul_of_pos_left _ D.gp
  have he := D.extra_pos
  rw [D.extra_eq] at he
  linarith only [he]

theorem excess_eq : D.g * (D.n - D.δ - D.opening) =
    D.E.coeff 3 + D.span * D.E.coeff 4 := by
  unfold span
  linear_combination D.third_eq + (D.n - D.δ) * D.top_eq

theorem excess_nonneg : 0 ≤ D.n - D.δ - D.opening := by
  apply nonneg_of_mul_nonneg_right _ D.gp
  rw [D.excess_eq]
  exact add_nonneg (D.width.coeff 3) (mul_nonneg D.span_pos.le (D.width.coeff 4))

theorem loss_bound : D.mass * (1 - D.p / D.g) < D.accountGap := by
  have ha := D.ap
  have hi := ha.trans D.ai
  have hk := hi.trans D.ik
  have hc := D.width.coeff 3
  have hs : D.mass * D.E.coeff 4 ≤ D.allowance D.k := by
    unfold allowance mass
    rw [mul_comm _ (D.E.coeff 4)]
    exact le_add_of_nonneg_left (add_nonneg (D.width.coeff 2) (by positivity))
  apply lt_of_mul_lt_mul_left _ D.gp.le
  rw [mul_left_comm, mul_sub, mul_one, mul_div_cancel₀ _ D.gp.ne', D.top_eq]
  exact hs.trans_lt D.price_lt


end SPR.N9.Width115.Axis
end
