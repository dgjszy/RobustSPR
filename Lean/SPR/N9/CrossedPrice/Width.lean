import SPR.N9.CrossedPrice.Jet

/-!
# Two affine estimates with one width reading

Both derivatives are bounded using W(x). On the early side we drop the
two strictly negative terms at c and d. This makes the comparison strict.
-/
namespace SPR.N9.CrossedPrice
noncomputable section
open Polynomial SPR.N8

variable {z x c d u v s j b : ℝ} {M W : ℝ[X]}

def early (z u v : ℝ) := 2 * (1 / (u - z) + 1 / (v - z))

def due (c d u v z x : ℝ) :=
  2 - (x - z) * (4 / x + weight c d u v x)

def credit (u v z x : ℝ) :=
  2 + (x - z) * (4 / x + early z u v)

def balance (c d u v z x : ℝ) :=
  ratio c d u v x * due c d u v z x - ratio c d u v z * credit u v z x

theorem width_cap (hw : Middle.Width W) (hz : 0 < z) (hx : z ≤ x) :
    W.derivative.eval z ≤ 4 / x * W.eval x := by
  have hh : Middle.slope W x ≤ 4 / x := Interval.cap hw (hz.trans_le hx)
  rw [Middle.slope, div_le_iff₀ (hw.pos x (hz.trans_le hx))] at hh
  refine le_trans ?_ hh
  rw [eval_eq_sum_range, eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_derivative]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hx _)
    (mul_nonneg (hw.coeff _) (by positivity))

theorem unpaid (hc : z < c) (hd : z < d) (u v : ℝ) :
    weight c d u v z < early z u v := by
  have hu : 1 / (z - u) = -(1 / (u - z)) := by rw [← div_neg, neg_sub]
  have hv : 1 / (z - v) = -(1 / (v - z)) := by rw [← div_neg, neg_sub]
  have ha := one_div_neg.mpr (sub_neg.mpr hc)
  have hb := one_div_neg.mpr (sub_neg.mpr hd)
  rw [weight, hu, hv, early]
  linarith only [ha, hb]

theorem start (hw : Middle.Width W) (hz : 0 < z) (hx : z < x)
    (hc : z < c) (hd : z < d) (hu : z < u) (hv : z < v) :
    (x - z) * (W.derivative.eval z + weight c d u v z * W.eval z) + 2 * W.eval z <
      credit u v z x * W.eval x := by
  have hm := hw.mono hz.le hx.le
  have hp : 0 < early z u v := mul_pos (by norm_num)
    (add_pos (one_div_pos.mpr (sub_pos.mpr hu)) (one_div_pos.mpr (sub_pos.mpr hv)))
  have hb := (mul_lt_mul_of_pos_right (unpaid hc hd u v) (hw.pos z hz)).trans_le
    (mul_le_mul_of_nonneg_left hm hp.le)
  have he := add_lt_add_of_le_of_lt (width_cap hw hz hx.le) hb
  unfold credit
  linarith only [hm, mul_lt_mul_of_pos_left he (sub_pos.mpr hx)]

theorem finish (hw : Middle.Width W) (hx : 0 < x) (hz : z < x) (c d u v : ℝ) :
    due c d u v z x * W.eval x ≤
      2 * W.eval x - (x - z) * (W.derivative.eval x + weight c d u v x * W.eval x) := by
  unfold due
  linarith only [mul_le_mul_of_nonneg_left (width_cap hw hx le_rfl) (sub_nonneg.mpr hz.le)]

end
end SPR.N9.CrossedPrice
