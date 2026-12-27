import SPR.N9.ArcPair.Both
import SPR.N9.ArcPair.Strict

/-!
# Keeping the two middle distances in the terminal product estimate
-/
namespace SPR.N9.ArcPair.Readings
noncomputable section

variable {Z H G x y r t U a : ℝ} (R : Readings Z H G x y)
include R

theorem strict : H * G * (2 * y + H + G) < x * (y ^ 2 - H * G) :=
  strict_product R.left R.step R.end_lt R.first_pos R.second_pos R.bend R.rise

theorem keep (hr : 0 < r) (hr' : r ^ 2 ≤ H * G) : 2 * r ^ 2 < x * (y - r) :=
  strict_mean R.left (R.left.trans R.step) R.first_pos R.second_pos hr hr' R.strict

/-- The two distances cannot both approach the elementary product bound. -/
theorem square (hr : 0 < r) (hr' : r ^ 2 ≤ H * G) (ht : 0 ≤ t) :
    (Real.sqrt (t * (t + r)) + Real.sqrt (2 * r ^ 2)) ^ 2 < (t + x) * (t + y) := by
  have hp := R.keep hr hr'
  have hu : 0 < y - r := pos_of_mul_pos_right ((by positivity : 0 < 2 * r ^ 2).trans hp)
    R.left.le
  have hq : 0 ≤ x * (t + r) + t * (y - r) :=
    add_nonneg (mul_pos R.left (add_pos_of_nonneg_of_pos ht hr)).le (mul_nonneg ht hu.le)
  have he₁ := Real.sq_sqrt (mul_nonneg ht (add_nonneg ht hr.le))
  have he₂ := Real.sq_sqrt (show 0 ≤ 2 * r ^ 2 by positivity)
  have hb : 2 * Real.sqrt (t * (t + r)) * Real.sqrt (2 * r ^ 2) ≤
      x * (t + r) + t * (y - r) := by
    apply le_of_sq_le_sq _ hq
    rw [mul_pow,mul_pow,he₁,he₂]
    linarith only [sq_nonneg (x * (t + r) - t * (y - r)),
      mul_le_mul_of_nonneg_left hp.le (mul_nonneg ht (add_nonneg ht hr.le))]
  linarith only [hb,hp,he₁,he₂]

/-- The weight can be fixed at the right endpoint of a proposed interval. -/
theorem weighted (ha : 0 < a) (hw : y ^ 2 ≤ a * ((y + H) * (y + G))) :
    4 * (Z - y) * (Z * H * G - x * y ^ 2) ≤ x * y * a * (Z - 2 * y) ^ 2 := by
  have hx := R.left
  have hy := hx.trans R.step
  have hz := R.end_lt
  have hh := R.first_pos
  have hg := R.second_pos
  rcases lt_or_ge (x * y ^ 2) (Z * H * G) with he|he
  · obtain ⟨hp,hu⟩ := sharp_bill hx R.step R.bend he
    have hs : slope Z H G y < Z - 2 * y := by
      unfold slope
      linarith only [hh,hg,div_pos (mul_pos (mul_pos (hy.trans hz) hh) hg) (sq_pos_of_pos hy)]
    have ht := hu.trans (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hs hp.le (show (2 : ℕ) ≠ 0 by decide)) (mul_pos hx (sq_pos_of_pos hy)))
    have hl : (Z - y) * y ≤ a * arc Z H G y := by
      unfold arc
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hw (sub_pos.mpr hz).le]
    apply le_of_mul_le_mul_left _ hy
    linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr he.le),
      mul_lt_mul_of_pos_left ht ha]
  exact (mul_nonpos_of_nonneg_of_nonpos (by exact mul_nonneg (by norm_num) (sub_pos.mpr hz).le)
    (sub_nonpos.mpr he)).trans (by positivity)

end
end SPR.N9.ArcPair.Readings
