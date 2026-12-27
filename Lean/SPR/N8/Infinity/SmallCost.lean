import SPR.N8.Infinity.LinearTests
import SPR.N8.Infinity.Tiny

/-!
# Uniform bounds in the small right-scale strip

Use the weaker constant 1/3 in the positive-center test. The resulting
bounds for α are 14/100 and 8/1000, respectively. Keep a factor J in
the estimate of α k to avoid any loss as w tends to zero.
-/

namespace SPR.N8.Infinity.Model

noncomputable section

variable (M : Model)

theorem u_bound : M.chart.u < 2 / 3 := M.u_contact.trans M.contact_bound

variable (hw : M.chart.w ≤ 1 / 10)
include hw

theorem j_bound : M.chart.J ≤ 1 / 100 := by
  have h := pow_le_pow_left₀ M.chart.w_pos.le hw 2
  linarith only [h,M.J_w]

theorem small_cost :
    let c := M.chart
    c.α * c.k ^ 2 < (3.15 + 6 * c.k) * c.J ^ 2 := by
  let c := M.chart
  let B := c.limit (1+2*c.w^2)*c.J^2
  have hk := c.k_pos
  have ha := c.α_pos
  have hj := c.J_pos
  have hu := M.j_bound hw
  have hx := pow_le_pow_left₀ c.w_pos.le hw 2
  have hl : 3/2*B ≤ (3.15+6*c.k)*c.J^2 := by
    unfold B Chart.limit
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    dsimp only [c] at *
    linarith only [hu,hx,mul_lt_of_lt_one_left hk c.α_lt]
  apply LT.lt.trans_le _ hl
  have hp : 0 < B := by unfold B Chart.limit; positivity
  rcases le_total 0 M.n with hn | hn
  · have hb : c.limit (1+c.w^2)*c.J^2 ≤ B :=
      mul_le_mul_of_nonneg_right (c.limit_mono (by nlinarith only [sq_nonneg c.w])) (sq_nonneg _)
    rcases M.positive_linear hn with h | h
    · exact h.trans (by change _ < 3/2*B; linarith only [hb,hp])
    · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*c.k by positivity)
      calc
        _ ≤ (2*c.k+12*c.J)*(c.α*c.k^2) := by gcongr; linarith
        _ < _ := h
        _ ≤ 3*c.k*B := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by ring
  · rcases M.negative_linear hn with h | h
    · exact h.trans (by change B < _; linarith only [hp])
    · have hb : c.limit (3*c.w)*c.J^2 ≤ B :=
        mul_le_mul_of_nonneg_right (c.limit_mono (by nlinarith [sq_nonneg c.w])) (sq_nonneg _)
      exact h.trans (by linarith only [hb,hp])

theorem small_alpha : M.chart.α < 0.14 := by
  let c := M.chart
  have hk := M.away hw
  have hj := pow_le_pow_left₀ c.J_pos.le (M.j_bound hw) 2
  apply lt_of_mul_lt_mul_right _ (sq_nonneg c.k)
  apply (M.small_cost hw).trans_le
  apply le_trans (mul_le_mul_of_nonneg_left hj (by have := c.k_pos; positivity))
  dsimp only [c] at *
  nlinarith only [hk,sq_nonneg (M.chart.k-1/20)]

theorem small_product (hk : 1 / 4 ≤ M.chart.k) : M.chart.α * M.chart.k < 0.13 * M.chart.J := by
  let c := M.chart
  have hj : c.J ≤ 2/3*(1/10)^2 := by
    rw [← c.uw]
    exact mul_le_mul M.u_bound.le (pow_le_pow_left₀ c.w_pos.le hw 2)
      (sq_nonneg _) (by norm_num)
  have hp := c.k_pos
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [mul_assoc,← pow_two]
  apply (M.small_cost hw).trans_le
  rw [pow_two c.J,← mul_assoc,mul_right_comm (0.13:ℝ)]
  apply mul_le_mul_of_nonneg_right _ c.J_pos.le
  have h := mul_le_mul_of_nonneg_left hj (show 0 ≤ 3.15+6*c.k by positivity)
  dsimp only [c] at *
  linarith only [h,hk]

theorem smaller_alpha (hk : 1 / 4 ≤ M.chart.k) : M.chart.α < 0.008 := by
  have h := M.small_product hw hk
  nlinarith only [h,M.j_bound hw,
    mul_le_mul_of_nonneg_left hk M.chart.α_pos.le]

end
end SPR.N8.Infinity.Model
