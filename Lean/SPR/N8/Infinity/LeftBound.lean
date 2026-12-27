import SPR.N8.Infinity.Normalize
import SPR.N8.Infinity.Extremes

/-!
# Endpoint choice for the left price

The whole left price is bounded by one of its two values at w² and w.
For t at least 1/2 the larger endpoint suffices. Keep the contact
product in the adaptive test to bound the radius from below.
-/

namespace SPR.N8.Infinity

open Set

noncomputable section

namespace Chart

variable (c : Chart)

/-- Common cost independent of the right root after clearing denominators. -/
def leftCost (t : ℝ) :=
  (1 - t) * (c.k + t) * (1 - c.α) * (c.k + c.J * t) ^ 4

/-- Common factor of the upper estimate, with a chosen contact product. -/
def leftGain (v t : ℝ) :=
  ((1 - c.α * t) * (1 - v * t)) ^ 2 * c.k * (c.k + c.J) ^ 3

/-- A strict comparison, with b the projected right scale. -/
def Price (v t b : ℝ) :=
  c.leftCost t * (c.k + b) < c.leftGain v t * (c.k + b * t) ^ 2

theorem gain_nonneg (v t : ℝ) : 0 ≤ c.leftGain v t :=
  mul_nonneg (mul_nonneg (sq_nonneg _) c.k_pos.le)
    (pow_nonneg (add_pos c.k_pos c.J_pos).le _)

theorem change_scale {t a b v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : c.Price v t a) (hle : (c.k + a * t) ^ 2 * (c.k + b) ≤ (c.k + b * t) ^ 2 * (c.k + a)) :
    c.Price v t b := by
  apply lt_of_mul_lt_mul_right _ (add_pos c.k_pos ha).le
  rw [mul_right_comm]
  exact (mul_lt_mul_of_pos_right h (add_pos c.k_pos hb)).trans_le
    (by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left hle (c.gain_nonneg _ _))

end Chart

namespace Model

variable (M : Model) {t : ℝ}

theorem price_B (ht : t ∈ Ico (0 : ℝ) 1) :
    M.chart.Price M.chart.contact t M.chart.B := by
  let c := M.chart
  have he : (c.P+c.H*t)^2 = c.Q^2*(c.k+c.h*t)^2 := by
    rw [← mul_pow,mul_add,mul_comm _ c.k,c.PQ,← mul_assoc,mul_comm c.Q c.h,c.HQ]
  have hh := M.norm_left ht ((M.quad_upper ht.1).trans_eq he)
  have hv : c.leftCost t * (c.k+c.r) < c.leftGain c.contact t * (c.k+c.h*t)^2 := by
    dsimp only [Chart.leftCost,Chart.leftGain]
    rw [mul_right_comm _ (_^4),mul_right_comm _ (_^3)]
    exact hh
  apply lt_of_mul_lt_mul_right _ (add_pos c.k_pos c.r_pos).le
  rw [mul_right_comm]
  exact (mul_lt_mul_of_pos_right hv (add_pos c.k_pos c.B_pos)).trans_le (by
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (c.left_move ht) (c.gain_nonneg _ _))

theorem price_large (ht : t ∈ Ico (0 : ℝ) 1) (hm : 1 / 2 ≤ t) :
    M.chart.Price M.chart.contact t M.chart.w := by
  let c := M.chart
  apply c.change_scale c.B_pos c.w_pos (M.price_B ht)
  apply sub_nonneg.mp
  rw [slope_eq]
  apply mul_nonneg (sub_nonneg.mpr (c.B_h.trans c.w_lower).le)
  have hb := c.B_pos
  have hk := c.k_pos
  have hw := c.w_pos
  have h₂ : 0 ≤ 2*t-1 := by linarith
  unfold slope
  change 0 ≤ c.B*c.k*t^2+c.B*t^2*c.w+(2*t-1)*c.k^2+c.k*t^2*c.w
  positivity

theorem price_choice (ht : t ∈ Ico (0 : ℝ) 1) :
    M.chart.Price M.chart.contact t (M.chart.w ^ 2) ∨
    M.chart.Price M.chart.contact t M.chart.w := by
  let c := M.chart
  have hw := sq_pos_of_pos c.w_pos
  have hbw := c.B_h.trans c.w_lower
  rcases le_total (slope c.k t (c.w^2) c.B) 0 with h | h
  · left
    apply c.change_scale c.B_pos hw (M.price_B ht)
    apply sub_nonpos.mp
    rw [slope_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr c.B_lower).le h
  · right
    apply c.change_scale c.B_pos c.w_pos (M.price_B ht)
    apply sub_nonneg.mp
    rw [slope_eq]
    exact mul_nonneg (sub_pos.mpr hbw).le
      (h.trans (slope_mono c.k_pos hw.le c.B_lower.le hbw.le))

end Model

end
end SPR.N8.Infinity
