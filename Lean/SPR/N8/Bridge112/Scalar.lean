import Mathlib.Tactic

/-!
# An order-preserving reduction of the logarithmic derivative inequality
-/

namespace SPR.N8.Bridge112

open Polynomial

noncomputable section

/-- The quartic cancellation in the chord estimate. -/
private theorem quartic {a b d h s : ℝ} (ha : 0 < a) (hab : a < b) (hh : 0 < h)
    (hd : h < d) (hs : d < s) :
    let v := s-d+h
    (s + a) * (b + d) * (a + h) * (b + v) < (s + b) * (a + d) * (b + h) * (a + v) := by
  dsimp
  have hp := hh.trans (hd.trans hs)
  linear_combination mul_pos (mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hs))
    (sub_pos.mpr hd)) (add_pos (add_pos (add_pos hp ha) (ha.trans hab)) hh)

/-- A lower bound for the reciprocal distance to the first weak odd root. -/
theorem scalar {a b c d h s : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hh : 0 < h) (hd : h < d) (hs : d < s)
    (hc : a * (s + b) * (a + d) * (b + h) / (b * (s + a) * (b + d) * (a + h)) < (c - b) / (c - a)) :
    2 * a < c - a - b + (s - d + h) := by
  let v := s-d+h
  have hv : 0 < v := add_pos (sub_pos.mpr hs) hh
  have hb := ha.trans hab
  have hp := hh.trans hd
  have hq := hp.trans hs
  have he : a*(b+v)/(b*(a+v)) < (c-b)/(c-a) := by
    apply lt_trans _ hc
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linear_combination a*b*(quartic ha hab hh hd hs)
  rw [div_lt_div_iff₀ (by positivity) (sub_pos.mpr (hab.trans hbc))] at he
  have hz : a*b < (c-a-b)*v := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hab).le
    linarith only [he]
  change 2*a < c-a-b+v
  apply lt_of_mul_lt_mul_right _ hv.le
  linarith only [hz,sq_nonneg (v-a),mul_pos ha (sub_pos.mpr hab)]

end
end SPR.N8.Bridge112
