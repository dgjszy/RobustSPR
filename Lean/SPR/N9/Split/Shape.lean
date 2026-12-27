import Mathlib.Tactic

/-!
# The shifted gain functional and two homogeneous endpoint squares
-/

namespace SPR.N9.Split

noncomputable section

/-- The gain after both prices, as a function of the common lower bound. -/
def gain (c t : ℝ) := t + (1 - c/t)/2

def inc (c e q : ℝ) := c * (c + e) / ((1 + c + e) * (1 + q))
def bound (c e q : ℝ) := gain c (1 + inc c e q)

variable {c s t e q : ℝ}

theorem gain_mono (hc : 0 ≤ c) (hs : 0 < s) (h : s ≤ t) :
    gain c s ≤ gain c t := by
  have := div_le_div_of_nonneg_left hc hs h
  unfold gain
  linarith

theorem gain_strict (hc : 0 ≤ c) (hs : 0 < s) (h : s < t) :
    gain c s < gain c t := by
  have := div_le_div_of_nonneg_left hc hs h.le
  unfold gain
  linarith

theorem inc_pos (hc : 0 < c) (he : 0 ≤ e) (hq : 0 ≤ q) : 0 < inc c e q := by
  unfold inc
  positivity

private theorem criterion {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < 12 * (b + a) ^ 2 - 11 * b * (b + a) - 6 * c * b ^ 2) :
    17/12 < gain c (1 + a/b) := by
  have ht : 0 < 1 + a/b := by positivity
  unfold gain
  apply lt_of_mul_lt_mul_right _ ht.le
  rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,sub_mul,div_mul_cancel₀ c ht.ne',one_mul]
  field_simp
  linarith only [h]

theorem endpoint_zero (hc : 0 < c) (hu : c < 1) : 17/12 < bound c 0 0 := by
  apply criterion (by positivity) (by positivity)
  let v := 1-c
  have hv : 0 < v := sub_pos.mpr hu
  have hp : 0 < (v^2-2*c^2)^2 + 14*c^4 + 3*c^3*v := by positivity
  unfold v at hp
  linarith only [hp]

theorem endpoint_high (hc : 0 < c) (hu : c < 1) :
    17/12 < bound c (2 - 3*c/2) (2 - 3*c/2) := by
  have hq : 0 < 2 - 3*c/2 := by linarith
  generalize hz : 2 - 3*c/2 = z at *
  apply criterion (by positivity) (by positivity)
  let v := 1-c
  have hv : 0 < v := sub_pos.mpr hu
  have hp : 0 < c*(76*(c^2-v^2)^2 + 83*c^4 + 164*v^4) +
      v*(264*(c^2-v^2)^2 + 97*c^4 + 168*v^4) := by positivity
  rw [← hz]
  unfold v at hp
  linarith only [hp]
end
end SPR.N9.Split

