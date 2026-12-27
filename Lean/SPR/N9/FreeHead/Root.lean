import SPR.N9.FreeDebit.Margin

/-!
# The two partial fractions give a discriminant with no radical expression
-/

noncomputable section
namespace SPR.N9.FreeHead

/-- Keep the actual location of the third contact until the square is completed. -/
theorem root_disc {x c u m : ℝ} (hx : 0 < x) (hxc : x < c) (hu : 0 < u)
    (hm : m < 1) (hm' : 1 ≤ 2 * m)
    (h : m * ((c + u) / (c - x)) + (2 * m - 1) * (u / x) < 1) :
    u < c ∧ 4 * (2 * m - 1) * u * c < (1 - m) ^ 2 * (c - u) ^ 2 := by
  have hc := hx.trans hxc
  have h₁ : x ^ 2 + (2 * m - 1) * u * c < (1 - m) * (c - u) * x := by
    have hd := sub_pos.mpr hxc
    field_simp at h
    linarith only [h]
  have h₂ := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hm') hu.le) hc.le)
  have h₃ := pos_of_mul_pos_left (h₂.trans h₁) hx.le
  refine ⟨sub_pos.mp (pos_of_mul_pos_right h₃ (sub_nonneg.mpr hm.le)),?_⟩
  linarith only [h₁,sq_nonneg (2 * x - (1 - m) * (c - u))]

theorem small_opening {u c m : ℝ} (hu : 0 < u) (hc : u < c) (hm : m < 1)
    (ht : 3 ≤ 5 * m) (hd : 4 * (2 * m - 1) * u * c < (1 - m) ^ 2 * (c - u) ^ 2) :
    2 * u < (1 - m) * c := by
  have hp := hu.trans hc
  have he := sub_pos.mpr hm
  have ha := mul_le_mul_of_nonneg_right (show 2 * (1 - m) ≤ 4 * (2 * m - 1) by linarith only [ht])
    (mul_pos hu hp).le
  have hb := mul_lt_mul_of_pos_left
    (show (c - u) ^ 2 < c ^ 2 by nlinarith only [mul_pos hu (sub_pos.mpr hc),sq_pos_of_pos hu])
    (sq_pos_of_pos he)
  apply lt_of_mul_lt_mul_left _ (mul_pos he hp).le
  linarith only [ha,hb,hd]


end SPR.N9.FreeHead
end
