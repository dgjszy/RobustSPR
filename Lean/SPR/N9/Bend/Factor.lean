import Mathlib.Tactic

/-!
# Cancellation of an affine pair with a quadratic remainder
-/

namespace SPR.N9.Bend

noncomputable section


variable {a b c y Y T : ℝ}

theorem carry (h : Y * (1 + a * y + y ^ 2) ≤ T) (hy : 0 < y) (hp : 0 < Y)
    (h₁ : c < a) (h₂ : c < b) (hb : 0 ≤ b) :
    Y * (1 + c * y) * (1 + (a + b - c) * y + y ^ 2) < T * (1 + b * y) := by
  have ht := mul_le_mul_of_nonneg_right h
    (show 0 ≤ 1 + b * y from by positivity)
  have he := mul_pos (mul_pos (mul_pos hp (sub_pos.mpr h₁)) (sub_pos.mpr h₂))
    (pow_pos hy 2)
  linarith only [he,ht,mul_pos (mul_pos hp (sub_pos.mpr h₂)) (pow_pos hy 3)]

theorem add_line (h : Y * (1 + a * y + y ^ 2) < T) (hy : 0 < y) (hp : 0 < Y)
    (ha : 0 < a) (hb : 0 ≤ b) :
    Y * (1 + (a + b) * y + y ^ 2) < T * (1 + b * y) := by
  have ht := mul_lt_mul_of_pos_right h (show 0 < 1 + b * y from by positivity)
  linarith only [ht,mul_nonneg (mul_nonneg (mul_pos hp ha).le hb) (sq_nonneg y),
    mul_nonneg (mul_nonneg hp.le hb) (pow_pos hy 3).le]

theorem past (h : Y * (1 + a * y + y ^ 2) < T) (hy : 0 < y) (hp : 0 < Y)
    (ha : 0 < a) (hc : 0 ≤ c) (hb : b ≤ c) (h₁ : b * y < 1) :
    (1 - c * y) * Y * (1 + (a + c - b) * y + y ^ 2) < (1 - b * y) * T := by
  have ht := mul_lt_mul_of_pos_left h (sub_pos.mpr h₁)
  have he := mul_nonneg (mul_nonneg (mul_pos hp (add_pos_of_pos_of_nonneg ha hc)).le
    (sub_nonneg.mpr hb)) (sq_nonneg y)
  linarith only [ht,he,mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hb)) (pow_pos hy 3).le]

theorem forward (h : T * (1 + a * y) ≤ Y) (hy : 0 < y) (hp : 0 < T)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : c ≤ b) (hn : 0 < 1 - b * y) :
    T * (1 - b * y) * (1 + (a + b - c) * y) ≤ Y * (1 - c * y) := by
  have ht := mul_le_mul_of_nonneg_right h
    (show 0 ≤ 1 - c * y by linarith only [hn,mul_le_mul_of_nonneg_right hb hy.le])
  linarith only [ht,mul_nonneg (mul_nonneg (mul_nonneg hp.le (add_nonneg ha (hc.trans hb)))
    (sub_nonneg.mpr hb)) (sq_nonneg y)]

end
end SPR.N9.Bend

