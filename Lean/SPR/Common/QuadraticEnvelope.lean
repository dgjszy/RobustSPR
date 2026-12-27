import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Strict envelopes for real quadratics with nested root intervals -/

namespace SPR

/-- A positive leading coefficient and positive determinant give a strictly positive quadratic. -/
theorem quadratic_pos {a b c : ℝ} (ha : 0 < a) (hd : 0 < 4 * a * c - b ^ 2)
    (t : ℝ) : 0 < a * t ^ 2 + b * t + c := by
  have hs := sq_nonneg (2 * a * t + b)
  have hi : 4 * a * (a * t ^ 2 + b * t + c) =
      (2 * a * t + b) ^ 2 + (4 * a * c - b ^ 2) := by ring
  have hp : 0 < 4 * a * (a * t ^ 2 + b * t + c) := by linarith
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * a)).mp hp

/-- Scaling by the ratio of interval lengths puts the outer-root quadratic strictly below
its inner-root counterpart at every real argument. -/
theorem nested_quadratics {l u v r : ℝ} (hlu : l < u) (huv : u < v) (hvr : v < r)
    (t : ℝ) : (v - u) / (r - l) * (t - l) * (t - r) < (t - u) * (t - v) := by
  let a := r - l - v + u
  let b := -(r - l) * (u + v) + (v - u) * (l + r)
  let c := (r - l) * u * v - (v - u) * l * r
  have ha : 0 < a := by dsimp [a]; linarith
  have hid : 4 * a * c - b ^ 2 = 4 * (v - u) * (u - l) * (r - v) * (r - l) := by
    dsimp [a, b, c]
    ring
  have hrl : 0 < r - l := by linarith
  have hd : 0 < 4 * a * c - b ^ 2 := by
    rw [hid]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr huv))
      (sub_pos.mpr hlu)) (sub_pos.mpr hvr)) hrl
  have hp := quadratic_pos ha hd t
  have heq : a * t ^ 2 + b * t + c =
      (r - l) * (t - u) * (t - v) - (v - u) * (t - l) * (t - r) := by
    dsimp [a, b, c]
    ring
  rw [heq] at hp
  apply (mul_lt_mul_iff_right₀ hrl).mp
  calc
    (r - l) * ((v - u) / (r - l) * (t - l) * (t - r)) =
        (v - u) * (t - l) * (t - r) := by field_simp
    _ < (r - l) * ((t - u) * (t - v)) := by nlinarith only [hp]

end SPR
