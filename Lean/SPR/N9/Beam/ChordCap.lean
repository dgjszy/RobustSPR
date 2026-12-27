import Mathlib.Tactic

/-!
# Two affine bounds replace the degree-ten sign calculation
-/

namespace SPR.N9.Beam

noncomputable section


/-- On the last interval the reciprocal gain needs only an affine lower bound. -/
def gainLine (t : ℝ) := (7 * t - 1) / 4
def pivotLine (t : ℝ) := (117 * t - 20) / 100
def rootLine (t : ℝ) := (76 + 23 * t) / 100

namespace Cap
variable {t : ℝ}

theorem pivot (ha : 9 / 13 ≤ t) (hb : t ≤ 1) :
    (1 - pivotLine t) * (1 + t) ≥ 2 * (1 - 97 / 100 * t) := by
  unfold pivotLine
  have hs : 0 ≤ 117 * t - 80 := by linarith only [ha]
  linarith only [mul_nonneg (sub_nonneg.mpr hb) hs]

theorem gain (ha : 9 / 13 ≤ t) (hb : t ≤ 1) :
    (gainLine t - 1) * (t * (1 + t)) ≤ 2 * t ^ 2 - 1 := by
  have hs : 0 ≤ 7 * t ^ 2 + t - 4 := by
    nlinarith only [ha,sq_nonneg (t - 9 / 13)]
  unfold gainLine
  linarith only [mul_nonneg (sub_nonneg.mpr hb) hs]

theorem gain_pos (ha : 9 / 13 ≤ t) : 0 < gainLine t := by
  unfold gainLine
  linarith only [ha]

theorem gain_small (ha : 9 / 13 ≤ t) : gainLine t / 4 < 79 / 200 * pivotLine t := by
  unfold gainLine pivotLine
  linarith only [ha]

theorem root_small (ha : 9 / 13 ≤ t) (hb : t ≤ 1) :
    rootLine t ^ 2 < 1 - 79 / 200 * (1 - pivotLine t) := by
  unfold rootLine pivotLine
  linarith only [ha,hb,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem total (ha : 9 / 13 ≤ t) (hb : t ≤ 1) :
    1 + 2 * t ^ 2 < (rootLine t + gainLine t / 2) ^ 2 := by
  unfold rootLine gainLine
  linarith only [ha,hb,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem square {a b O : ℝ} (hb : 0 ≤ b) (h₀ : 0 < O) (h₁ : O < 1) :
    (a + b / 2) ^ 2 ≤ (1 + O * (b - 1)) * (a ^ 2 / (1 - O) + (b / 4) / O) := by
  have hid : (1 + O * (b - 1)) * (a ^ 2 / (1 - O) + (b / 4) / O) - (a + b / 2) ^ 2 =
      b * (a * O - (1 - O) / 2) ^ 2 / (O * (1 - O)) := by
    have hp := sub_pos.mpr h₁
    field_simp
    ring
  rw [← sub_nonneg,hid]
  exact div_nonneg (mul_nonneg hb (sq_nonneg _)) (mul_pos h₀ (sub_pos.mpr h₁)).le

end Cap

end
end SPR.N9.Beam

