import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar inequalities for the nonic four-node bound

The middle weights pay for a possible deficit in the right coefficient. The
proof uses a square with a positive remainder and a second square in the ratio
of the low roots. This is the last step of the proof of (1981).
-/

namespace SPR.N9.Variance

/-- Cauchy's two-term bound, retaining its common denominator. -/
theorem square_pair {y r : ℝ} (hy : 0 < y) (hy' : y < 1) (t : ℝ) :
    (1 - y) * (1 - t) ^ 2 / (r ^ 2 * y + 2 * (1 - y)) ≤
      (r * t - (1 - t)) ^ 2 / 2 + (1 - y) / y * t ^ 2 := by
  have hy₁ := sub_pos.mpr hy'
  have hd : 0 < r ^ 2 * y + 2 * (1 - y) := by positivity
  apply sub_nonneg.mp
  have h :
      (r * t - (1 - t)) ^ 2 / 2 + (1 - y) / y * t ^ 2 -
        (1 - y) * (1 - t) ^ 2 / (r ^ 2 * y + 2 * (1 - y)) =
      ((r ^ 2 * y + 2 * (1 - y)) * t - r * y * (1 - t)) ^ 2 /
        (2 * y * (r ^ 2 * y + 2 * (1 - y))) := by
    field_simp
    ring
  rw [h]
  positivity

/-- A shortfall of at most a third of the unused interval is affordable
when the cross-term coefficient has square at most three. -/
theorem cover_deficit {y r L C : ℝ} (hy : 0 < y) (hy' : y < 1) (hL : 0 < L)
    (hc : L ≤ C ∨ (L - L * (1 - y) / 3 ≤ C ∧ r ^ 2 ≤ 3)) (t : ℝ) :
    0 ≤ (r * t - (1 - t)) ^ 2 / 2 + (1 - y) / y * t ^ 2 +
      (C / L - 1) * (1 - t) ^ 2 := by
  have h₁ := sub_pos.mpr hy'
  rcases hc with hc | ⟨hc, hr⟩
  · have hp : 0 ≤ C / L - 1 := sub_nonneg.mpr ((one_le_div hL).2 hc)
    positivity
  have hd : 0 < r ^ 2 * y + 2 * (1 - y) := by positivity
  have hd' : r ^ 2 * y + 2 * (1 - y) ≤ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hr hy.le, hy']
  have hw := div_le_div_of_nonneg_left
    (show 0 ≤ (1 - y) * (1 - t) ^ 2 by positivity) hd hd'
  have hh : 1 - (1 - y) / 3 ≤ C / L := (le_div_iff₀ hL).2 (by linarith)
  linarith only [hw.trans (square_pair hy hy' (r := r) t),
    mul_le_mul_of_nonneg_right hh (sq_nonneg (1 - t))]

/-- The common part of the left-coefficient estimate. -/
theorem low_ratio_square {q n s : ℝ} (hq : 0 < q) (hqn : q ≤ n)
    (hs : 0 < s) (hs' : s < 1) :
    4 * q + q ^ 2 + (1 + q) * (n - q) <
      q * (1 + n / (1 - s)) + (1 + n) / s - 1 := by
  have h₁ := sub_pos.mpr hs'
  have h₂ := sub_nonneg.mpr hqn
  apply sub_pos.mp
  have he :
      q * (1 + n / (1 - s)) + (1 + n) / s - 1 -
        (4 * q + q ^ 2 + (1 + q) * (n - q)) =
      (q * s - 1 + s) ^ 2 / (s * (1 - s)) + q * (1 - s) / s +
        (n - q) * (q * s / (1 - s) + (1 - s) / s) := by
    field_simp
    ring
  rw [he]
  positivity

end SPR.N9.Variance

