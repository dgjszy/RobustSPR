import SPR.N9.OuterOdds.Ratio

/-!
# Closed-form replacement for bisection of the two-pole comparison
-/
noncomputable section
namespace SPR.N9.OuterOdds

/-- The stable formula is valid when the coefficient is one, too. -/
def lower (r B : ℝ) := 2 * r / (1 + r + Real.sqrt ((1 - r) ^ 2 + 4 * r / B))

theorem lower_lt {r B φ : ℝ} (hr : 0 < r) (hB : 0 < B) (hφ : 0 < φ)
    (h : B * (r - φ) * (1 - φ) < φ ^ 2) :
    lower r B < φ := by
  have he : (2 * r / φ - (1 + r)) ^ 2 < (1 - r) ^ 2 + 4 * r / B := by
    field_simp
    linarith only [mul_lt_mul_of_pos_left h hr]
  have hh := (Real.sqrt_lt_sqrt (sq_nonneg _) he)
  rw [Real.sqrt_sq_eq_abs] at hh
  have ht := lt_of_le_of_lt (le_abs_self _) hh
  unfold lower
  rw [div_lt_iff₀ (by positivity), mul_comm φ, ← div_lt_iff₀ hφ]
  linarith only [ht]

/-- Lower endpoints for the coefficient and pole ratio may be used separately. -/
theorem lower_bound (C : Pole44.Chart) {r B : ℝ} (hr : 0 < r) (hB : 0 < B)
    (hu : r ≤ gap C C.j / gap C C.ν)
    (hv : B ≤ C.headPrice C.h / ((1 - gap C C.j) * (1 - gap C C.ν))) :
    lower r B < gap C C.h / gap C C.ν := by
  have hm := gap_pos C (C.xh.trans C.hν)
  have hφ := div_pos (gap_pos C C.xh) hm
  have hφ₁ : gap C C.h / gap C C.ν < 1 := (div_lt_one hm).mpr (late_strict C C.hν)
  apply lower_lt hr hB hφ
  rcases le_or_gt r (gap C C.h / gap C C.ν) with he | he
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr he))
      (sub_nonneg.mpr hφ₁.le)).trans_lt (sq_pos_of_pos hφ)
  refine lt_of_le_of_lt ?_ (ratio_quadratic C)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hv (sub_le_sub_right hu _) (sub_nonneg.mpr he.le) (hB.le.trans hv))
    (sub_nonneg.mpr hφ₁.le)

end SPR.N9.OuterOdds
end
