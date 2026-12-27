import SPR.N8.Middle.Spacing

/-!
# A two-point estimate for the growing reciprocal gap

Only the change of the remote terms enters. A strict inequality is
retained by their positive cross term.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Middle

variable {u v s x c d i j a b : ℝ}

theorem crossing (huv : u < v) (hvs : v < s) (hsx : s < x)
    (hc : 0 < c) (hd : 0 < d) (hi : i < 1) (hj : j < 1)
    (hcd : d - c ≤ (v - u) * (gap x u * d + gap x v * c))
    (ha : a ≤ i * gap x u) (hb : b ≤ j * gap x v)
    (eu : gap s u = 2 * gap x u + c - a) (ev : gap s v = 2 * gap x v + d - b) :
    (v - u) * (2 - 2 * (i + j) + i * j) * (gap x u * gap x v) < a - b := by
  have hvx := hvs.trans hsx
  have h₁ := gap_pos (huv.trans hvx)
  have h₂ := gap_pos hvx
  have ht : (2-i)*gap x u+c ≤ gap s u := by linarith only [ha,eu]
  have ht' : (2-j)*gap x v+d ≤ gap s v := by linarith only [hb,ev]
  have hp : 0 < (2-j)*gap x v+d :=
    add_pos (mul_pos (by linarith only [hj]) h₂) hd
  have hh : (2-i)*(2-j)*(gap x u*gap x v)+(gap x u*d+gap x v*c) <
      gap s u*gap s v := by
    apply lt_of_lt_of_le _ (mul_le_mul ht ht' hp.le (gap_pos (huv.trans hvs)).le)
    linarith only [mul_pos (sub_pos.mpr hi) (mul_pos h₁ hd),
      mul_pos (sub_pos.mpr hj) (mul_pos h₂ hc),mul_pos hc hd]
  linarith only [mul_lt_mul_of_pos_left hh (sub_pos.mpr huv),
    change huv hvs,change huv hvx,hcd,eu,ev]

theorem residual {p q r t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (ht : 0 < t) (ha : p + q < 1 / 2) (hb : r + t < 1) :
    2 * p * q + 3 * r * t < 2 - 2 * ((2 * p - r) + (2 * q - t)) + (2 * p - r) * (2 * q - t) ∧
    2 * p * q + 3 * r * t < 2 - 2 * (p + q) + p * q := by
  have hu : 4*r*t ≤ r+t := by
    linarith only [sq_nonneg (r-t),mul_nonneg (add_pos hr ht).le (sub_nonneg.mpr hb.le)]
  have hv : 4*p*q ≤ 1/4 := by
    linarith only [sq_nonneg (p-q),pow_le_pow_left₀ (add_pos hp hq).le ha.le 2]
  constructor
  · linarith only [ha,hu,mul_pos hp hq,mul_pos hr ht,
      mul_pos (show 0 < 1-2*p by linarith only [ha,hq]) ht,
      mul_pos (show 0 < 1-2*q by linarith only [ha,hp]) hr]
  · linarith only [ha,hb,hu,hv]

end
end SPR.N8.Twin
