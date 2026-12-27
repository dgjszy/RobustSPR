import SPR.N8.Head11.Convex

/-!
# The first two poles and the finite tangent estimate
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

variable {a c t : ℝ}

theorem front (ht : 0 < t) (hc : c < 1) (ha : 0 < t + c - 2 * a) :
    (1 - t) * (1 - c) * (1 + (t + c - 2 * a)) ≤ (1 - a) ^ 2 := by
  linarith only [mul_pos (mul_pos ht (sub_pos.mpr hc)) ha,sq_nonneg (c-a)]

theorem tangent {x n k s l : ℝ} (ht : 0 < t) (h₁ : t < 1) (hc : c < 1)
    (ha : 0 < t + c - 2 * a) (hk : 0 < k) (hx : k < x) (hn : x < n)
    (hl : 1 < (1 + x) * l) (hs : 1 - l ≤ s) (hs' : s < 2 * x) :
    (1 - t) * (1 - c) * (1 + k) * (1 + (2 * n + 2 * x - k - s) + (t + c - 2 * a)) <
      ((1 + n) * (1 + x)) ^ 2 * ((1 - a) ^ 2 * l) := by
  have hw := late hk hx hn hl hs
  have hp := mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hc)
  have hq := add_pos zero_lt_one hk
  have hv := mul_pos (mul_pos hp hq) (mul_pos ha
    (show 0 < 2*n+2*x-k-s by linarith only [hk,hx,hn,hs']))
  have hh := mul_lt_mul_of_pos_left hw (mul_pos hp (add_pos zero_lt_one ha))
  have he := pos_of_mul_pos_right (zero_lt_one.trans hl)
    (add_pos zero_lt_one (hk.trans hx)).le
  have hi := mul_le_mul_of_nonneg_right (front ht hc ha)
    (mul_nonneg (sq_nonneg ((1+n)*(1+x))) he.le)
  linarith only [hh,hv,hi]

end
end SPR.N8.Head11
