import SPR.N9.FreeHead.Shape

/-!
# Lower expansion at the two later poles of the first price
-/

noncomputable section
namespace SPR.N9.FreeHead

/-- Extract the linear part without expanding the quartic at the contact. -/
theorem expand_first {r b δ : ℝ} (hr : 0 < r) (hb : r < b) (hδ : r < δ) :
    1 + r / b + 2 * r / δ < b / (b - r) * (δ / (δ - r)) ^ 2 := by
  have h₀ := hr.trans hb
  have h₁ := hr.trans hδ
  have ha : 1 + r / b < b / (b - r) := by
    have := sub_pos.mpr hb
    field_simp
    linarith only [sq_pos_of_pos hr]
  have hd : 1 + r / δ < δ / (δ - r) := by
    have := sub_pos.mpr hδ
    field_simp
    linarith only [sq_pos_of_pos hr]
  have ht := pow_lt_pow_left₀ hd (by positivity) (by decide : (2:ℕ) ≠ 0)
  have he := mul_lt_mul_of_pos_left ht (show 0 < 1 + r / b by positivity)
  have hx := mul_lt_mul_of_pos_right ha (sq_pos_of_pos
    (div_pos h₁ (sub_pos.mpr hδ)))
  set x := r / b
  set y := r / δ
  have px : 0 < x := div_pos hr h₀
  have py : 0 < y := div_pos hr h₁
  rw [mul_div_assoc]
  linarith only [he,hx,mul_pos px py,mul_pos px (sq_pos_of_pos py),sq_pos_of_pos py]

/-- The first contact bounds the weighted sum of all three reciprocals. -/
theorem first_price {r a b δ : ℝ} (hr : 0 < r) (ha : r < a) (hb : r < b) (hδ : r < δ)
    (h : a * b * δ ^ 2 < 2 * ((a - r) * (b - r)) * (δ - r) ^ 2) :
    2 * r / a + r / b + 2 * r / δ < 1 := by
  have hp := hr.trans ha
  have he : b / (b - r) * (δ / (δ - r)) ^ 2 < 2 * ((a - r) / a) := by
    have := sub_pos.mpr hb
    have := sub_pos.mpr hδ
    field_simp
    linarith only [h]
  have ht := (expand_first hr hb hδ).trans he
  rw [sub_div,div_self hp.ne'] at ht
  simp only [mul_div_assoc] at ht ⊢
  linarith only [ht]


end SPR.N9.FreeHead
end
