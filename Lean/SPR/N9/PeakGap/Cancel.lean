import Mathlib.Tactic

/-!
# Eliminate both high distances with one pair of multipliers

u = L-z and x = h-z in image coordinates. The strict fourth charge,
the third threshold and the narrow fifth secant are all kept until
after clearing the two prices. No estimate requires taking a root.
-/

namespace SPR.N9.PeakGap

variable {A σ p u x y j n : ℝ}

/-- The third threshold can be equal to the high ratio. -/
theorem cancel (ha : 1 < A) (hs : 0 < σ) (hc : σ * A < 1)
    (hu : 0 < u)
    (hj : 0 < j) (hn : j < n)
    (hm : x + p ≤ A * (u + p)) (hr : (x - u) * j < u * (x + p - y))
    (ht : u * n < σ * x * j) :
    σ * y * (n - σ * A * j) <
      (n - σ * j) * (σ * A * p - (n - σ * A * j)) := by
  have hd : 0 < n - σ * A * j :=
    sub_pos.mpr ((mul_lt_of_lt_one_left hj hc).trans hn)
  have h₁ : n - σ * j < σ * (x + p - y) := by
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [ht,mul_lt_mul_of_pos_left hr hs]
  have h₂ : x * (n - σ * A * j) < (A - 1) * n * p := by
    linarith only [mul_le_mul_of_nonneg_left hm (hj.trans hn).le,
      mul_lt_mul_of_pos_left ht (zero_lt_one.trans ha)]
  linarith only [mul_lt_mul_of_pos_right h₁ hd,mul_lt_mul_of_pos_left h₂ hs]

/-- In particular the full price ratio bounds the sum of a width
and a strictly positive multiple of the distance to the outer pole. -/
theorem first (ha : 1 < A) (hs : 0 < σ) (hc : σ * A < 1)
    (hy : 0 < y) (hj : 0 < j) (hn : j < n)
    (ht : σ * y * (n - σ * A * j) <
      (n - σ * j) * (σ * A * p - (n - σ * A * j))) :
    n < σ * A * (p + j) := by
  have hd := sub_pos.mpr ((mul_lt_of_lt_one_left hj hc).trans hn)
  have hx := sub_pos.mpr ((mul_lt_of_lt_one_left hj
    ((lt_mul_of_one_lt_right hs ha).trans hc)).trans hn)
  linarith only [pos_of_mul_pos_right ((mul_pos (mul_pos hs hy) hd).trans ht) hx.le]

end SPR.N9.PeakGap
