import Mathlib.Tactic

/-!
# Two ordered slopes cross a common affine denominator
-/

namespace SPR.N9.Beam

noncomputable section


/-- One positive affine factor. The slope is allowed to have either sign. -/
def line (z a : ℝ) := 1 + a * z

variable {z a b c X Y : ℝ}

theorem line_pos (hz : 0 < z) (ha : 0 ≤ a) : 0 < line z a :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha hz.le)

theorem line_id (z a b c : ℝ) :
    line z a * line z b - line z c * line z (a + b - c) = (a - c) * (b - c) * z ^ 2 := by
  unfold line
  ring

theorem under (h : X ≤ Y * line z a) (hy : 0 ≤ Y)
    (ha : a ≤ c) (hb : c ≤ b) (hn : 0 ≤ line z b) :
    X * line z b ≤ Y * line z c * line z (a + b - c) := by
  refine (mul_le_mul_of_nonneg_right h hn).trans ?_
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hy
  rw [← sub_nonpos, line_id]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ha) (sub_nonneg.mpr hb)) (sq_nonneg _)

theorem higher (h : Y * line z a ≤ X) (hy : 0 ≤ Y)
    (ha : c ≤ a) (hb : c ≤ b) (hn : 0 ≤ line z b) :
    Y * line z c * line z (a + b - c) ≤ X * line z b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hn)
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hy
  rw [← sub_nonneg, line_id]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) (sq_nonneg _)

theorem head_cost (hz : 0 < z) (ha : 1 ≤ a) (hab : 0 < 1 - a * z)
    (hb : 0 < b) (hb' : b ≤ 1) :
    line z (b - 2 * (1 + a)) < ((1 - z) * (1 - a * z)) ^ 2 * line z b := by
  have hz' : z < 1 := by linarith only [hab,mul_le_mul_of_nonneg_right ha hz.le]
  have hp := mul_pos (sub_pos.mpr hz') hab
  have ha' : 0 < 1 + a := by linarith only [ha]
  have hh := line_pos hz hb.le
  by_cases hc : 1 - (1 + a) * z ≤ 0
  · refine lt_of_le_of_lt ?_ (mul_pos (pow_pos hp _) hh)
    unfold line
    linarith only [hc,mul_le_mul_of_nonneg_right (show b ≤ 1 + a by linarith only [ha,hb']) hz.le]
  have hu : 1 - (1 + a) * z < (1 - z) * (1 - a * z) := by
    linarith only [mul_pos (one_pos.trans_le ha) (pow_pos hz 2)]
  have hs := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hu (le_of_not_ge hc) (by decide : 2 ≠ 0)) hh
  apply lt_of_le_of_lt _ hs
  have hn : 0 ≤ (1 + a) - 2 * b := by linarith only [ha,hb']
  unfold line
  linarith only [mul_nonneg (mul_nonneg ha'.le hn) (sq_nonneg z),
    mul_pos (mul_pos (pow_pos ha' 2) hb) (pow_pos hz 3)]

end
end SPR.N9.Beam

