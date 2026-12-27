import Mathlib.Tactic

/-!
# A rational bound for the cost of two far poles
-/

namespace SPR.N9.Quartet

noncomputable section

/-- Transport a lower bound through the same linear fractional transformation. -/
structure Pair (B t q j g : ℝ) : Prop where
  bp : 1 < B
  tp : 0 < t
  qp : 0 < q
  jp : 0 < j
  gp : 0 < g
  estimate : (g + j / (1 + B * j) + q / (1 + B * q)) * (1 + B * t) < t

namespace Pair

variable {B t q j g : ℝ} (h : Pair B t q j g)
include h

theorem pos : 0 < B := zero_lt_one.trans h.bp

theorem clear :
    (1 + B * t) * (1 + B * q) * (1 + B * j) * g + q + j + 2 * B * q * j +
      B ^ 2 * q * j * t < t := by
  have hb := h.pos
  have hq := h.qp
  have hj := h.jp
  have hh := h.estimate
  field_simp at hh
  linarith only [hh]

theorem rough : q + j + 2 * B * q * j < t := by
  have hp := h.pos
  have hq := h.qp
  have hj := h.jp
  have ht := h.tp
  have hg := h.gp
  have ha : 0 < (1 + B * t) * (1 + B * q) * (1 + B * j) * g := by positivity
  have he : 0 < B ^ 2 * q * j * t := by positivity
  linarith only [ha,he,h.clear]

theorem sharp :
    (1 + B * q) ^ 2 * (1 + B * j) ^ 2 * g + q + j + 2 * B * q * j +
      B ^ 2 * q * j * t < t := by
  have hp := h.pos
  have hq := h.qp
  have hj := h.jp
  have hg := h.gp
  have hh : (1 + B * q) * (1 + B * j) < 1 + B * t := by
    linarith only [mul_lt_mul_of_pos_left h.rough hp,
      mul_pos (mul_pos (sq_pos_of_pos hp) hq) hj]
  linarith only [h.clear,mul_lt_mul_of_pos_right hh
    (show 0 < (1 + B * q) * (1 + B * j) * g by positivity)]

theorem main : q < t := by
  linarith only [h.rough,h.jp,mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2)
    h.pos) h.qp) h.jp]

theorem small (he : t < 2 * q) : 4 * B * j < 1 := by
  have hb := h.pos
  have hq := h.qp
  have hj := h.jp
  have hg := h.gp
  have hm := mul_lt_mul_of_pos_left h.main
    (show 0 < B ^ 2 * q * j by positivity)
  apply lt_of_mul_lt_mul_left _ hq.le
  linarith only [h.sharp,hm,he,
    mul_nonneg (sq_nonneg (B * q - 1)) hj.le,
    show 0 < (1 + B * q) ^ 2 * (1 + B * j) ^ 2 * g by positivity]

end Pair
end
end SPR.N9.Quartet

