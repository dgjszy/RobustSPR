import SPR.N8.Stack.Fall

/-!
# The two late poles of the quadratic quotient

A strict fall relative to two poles forces a strict fall on every
earlier chord. Both coefficients of the partial fractions are read
directly at positive arguments.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Twin

variable {R : Pair} {x y i j N n : ℝ}

def wall (N n t : ℝ) := (N-t)*(n-t)

theorem sign (h : x < y) (hn : N < n) :
    R.val y * wall N n x < R.val x * wall N n y ↔
      R.val N * ((n - x) * (n - y)) < R.val n * ((N - x) * (N - y)) := by
  conv_lhs => rw [← sub_pos]
  conv_rhs => rw [← sub_pos]
  have he : (y-x)*((n-N)*(R.val x*wall N n y-R.val y*wall N n x)) =
      (y-x)*((y-x)*(R.val n*((N-x)*(N-y))-R.val N*((n-x)*(n-y)))) := by
    unfold wall Pair.val quad
    ring
  have hh := mul_left_cancel₀ (sub_pos.mpr h).ne' he
  exact (mul_pos_iff_of_pos_left (sub_pos.mpr hn)).symm.trans
    (by rw [hh,mul_pos_iff_of_pos_left (sub_pos.mpr h)])

theorem initial (hN : 0 ≤ N) (hx : 0 < x) (h : x < y) (hy : y < N) (hn : N < n)
    (he : R.val y * wall N n x < R.val x * wall N n y) :
    R.p < N * n := by
  have h₁ := sub_pos.mpr hy
  have h₂ := sub_pos.mpr (h.trans hy)
  have h₃ := sub_pos.mpr (hy.trans hn)
  have h₄ := sub_pos.mpr (h.trans (hy.trans hn))
  have h₅ := sub_pos.mpr hn
  have h₆ := hx.trans (h.trans hy)
  have hm : n*(N-x) ≤ N*(n-x) := by linarith only [mul_pos hx h₅]
  have hc := mul_le_mul hm (sub_le_sub_right hn.le y) h₁.le (mul_pos h₆ h₄).le
  have hi : R.val N*n < R.val n*N := by
    apply lt_of_mul_lt_mul_right _ (mul_pos h₄ h₃).le
    linarith only [mul_lt_mul_of_pos_left ((sign h hn).mp he) (h₆.trans hn),
      mul_le_mul_of_nonneg_left hc (R.nn (hN.trans hn.le))]
  exact sub_pos.mp (pos_of_mul_pos_right (by rw [← R.chord]; exact sub_pos.mpr hi) h₅.le)

theorem from_right (hN : 0 ≤ N) (h : x < y) (hy : y < N) (hn : N < n)
    (hi : i < j) (hx : i ≤ x) (hj : j ≤ y)
    (he : R.val y * wall N n x < R.val x * wall N n y) :
    R.val j * wall N n i < R.val i * wall N n j := by
  have hr {a b : ℝ} (ha : a ≤ b) :
      (n-a)*(N-b) ≤ (n-b)*(N-a) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hn).le]
  have h₁ := sub_pos.mpr hy
  have h₂ := sub_pos.mpr (h.trans hy)
  have h₃ := sub_pos.mpr (hy.trans hn)
  have h₄ := sub_pos.mpr (h.trans (hy.trans hn))
  have h₅ := sub_pos.mpr (hx.trans_lt (h.trans hy))
  have h₆ := sub_pos.mpr (hj.trans_lt hy)
  have h₇ := sub_pos.mpr (hx.trans_lt (h.trans (hy.trans hn)))
  have h₈ := sub_pos.mpr (hj.trans_lt (hy.trans hn))
  have hh := mul_le_mul (hr hx) (hr hj) (by positivity) (by positivity)
  apply (sign hi hn).mpr
  apply lt_of_mul_lt_mul_right _ (mul_pos h₂ h₁).le
  linarith only [mul_le_mul_of_nonneg_left hh (R.nn hN),
    mul_lt_mul_of_pos_right ((sign h hn).mp he) (mul_pos h₅ h₆)]

end
end SPR.N8.Stack
