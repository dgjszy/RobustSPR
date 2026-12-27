import Mathlib.Tactic

/-!
# The constant term of a translated quartic on its first positive interval
-/

namespace SPR.N9.Shoulder

noncomputable section

/-- The two early roots are at most u and u+r. -/
def height (u r : ℝ) := 4 * u ^ 3 / 27 + r * u ^ 2 / 4

theorem early {t u r : ℝ} (ht : 0 < t) (hu : t < u) (hr : 0 ≤ r) :
    t * (u - t) * (u + r - t) ≤ height u r := by
  have hp := ht.trans hu
  have hh := mul_nonneg (sq_nonneg (u - 3 * t)) (show 0 ≤ 4 * u - 3 * t by linarith only [hp,hu])
  unfold height
  linarith only [hh,mul_nonneg hr (sq_nonneg (u - 2 * t))]

theorem height_pos {u r : ℝ} (hu : 0 < u) (hr : 0 ≤ r) :
    0 < height u r := by
  unfold height
  positivity

/-- Ratio to the square of the reading position is increasing. -/
theorem height_growth {u v f r : ℝ} (hu : 0 < u) (hv : u ≤ v)
    (hf : 0 < f) (hr : 0 ≤ r) :
    height u r * (f + v) ^ 2 ≤ height v r * (f + u) ^ 2 := by
  have hp := hu.trans_le hv
  have hh : u * (f + v) ≤ v * (f + u) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hv) hf.le]
  have ht := mul_le_mul (show 4 * u / 27 + r / 4 ≤ 4 * v / 27 + r / 4 by gcongr)
    (pow_le_pow_left₀ (by positivity) hh 2) (sq_nonneg _) (by positivity)
  unfold height
  linarith only [ht]

/-- The four coefficients of the homogeneous endpoint remainder. -/
theorem endpoint {g r : ℝ} (hg : 0 < g) (hr : 0 ≤ r) :
    let f := g + r
    let u := 13 * g / 10
    let z := f + u
    height u r * (2 + z / f + z / g) < z * f * g := by
  dsimp only
  unfold height
  have hp := add_pos_of_pos_of_nonneg hg hr
  field_simp
  apply sub_pos.mp
  ring_nf
  positivity
end
end SPR.N9.Shoulder

