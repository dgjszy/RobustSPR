import Mathlib.Tactic

/-!
# An exact chord estimate for the late factors

All increments include the length of the chord. The quadratic share l is
bounded at the two endpoints directly.
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

variable {x n k s l : ℝ}

theorem core (hx : 0 < x) (hn : x < n) {d : ℝ} (hd : x < d)
    (hl : 1 < (1 + x) * l) :
    1 + (2 * n + d) - (1 - l) < (1 + n) ^ 2 * (1 + d) * l := by
  have hp := hx.trans hn
  have hh : 0 < (1+n)^2*(1+d)-1 := by
    nlinarith only [hp,hx.trans hd,sq_nonneg n,
      mul_pos hp (hx.trans hd),mul_pos (sq_pos_of_pos hp) (hx.trans hd)]
  have h₁ : 0 < n^2+2*n*d-x*(2*n+d) := by
    linarith only [mul_pos hp (sub_pos.mpr hn),mul_pos hp (sub_pos.mpr hd),
      mul_pos (hx.trans hd) (sub_pos.mpr hn)]
  apply lt_of_mul_lt_mul_left _ (add_pos zero_lt_one hx).le
  linarith only [h₁,mul_pos (sq_pos_of_pos hp) (hx.trans hd),
    mul_lt_mul_of_pos_left hl hh]

theorem late (hk : 0 < k) (hx : k < x) (hn : x < n)
    (hl : 1 < (1 + x) * l) (hs : 1 - l ≤ s) :
    (1 + k) * (1 + (2 * n + 2 * x - k - s)) < (1 + n) ^ 2 * (1 + x) ^ 2 * l := by
  have ha := hk.trans hx
  have hp : 0 < l := pos_of_mul_pos_right (zero_lt_one.trans hl) (add_pos zero_lt_one ha).le
  have ht := core ha hn (show x < 2*x-k by linarith only [hx]) hl
  have he : 1+(2*n+2*x-k-s) < (1+n)^2*(1+(2*x-k))*l := by linarith only [hs,ht]
  linarith only [mul_lt_mul_of_pos_left he (add_pos zero_lt_one hk),
    mul_nonneg (mul_nonneg (sq_nonneg (1+n)) hp.le) (sq_nonneg (x-k))]

end
end SPR.N8.Head11
