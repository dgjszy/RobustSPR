import SPR.N9.Ratio.Log

/-!
# A product price at two marks gives a strict logarithmic derivative
-/

namespace SPR.N9.Minor

noncomputable section

open Ratio
section

variable {a b c x y z s h l : ℝ}

theorem min3 (hb : 0 < b)
    (hu : a ≤ 1) (hv : b ≤ 1) (hw : c ≤ 1) :
    a + b + c - 2 ≤ a * b * c := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv),
    mul_nonneg (sub_nonneg.mpr (show a * b ≤ 1 from mul_le_one₀ hu hb.le hv))
      (sub_nonneg.mpr hw)]

theorem shift_price (ha : 0 < a) (haw : a ≤ x) (hxh : x ≤ h) (hxl : x ≤ l)
    (hp : a * x * x < s * h * l) : a + 2 * x < s + h + l := by
  have hx := ha.trans_le haw
  have hh := hx.trans_le hxh
  have hl := hx.trans_le hxl
  have hm := mul_le_mul (haw.trans hxh) hxl hx.le hh.le
  apply lt_of_mul_lt_mul_right _ (mul_pos hh hl).le
  linarith only [hp,mul_nonneg (mul_nonneg (sub_nonneg.mpr hxh)
    (sub_nonneg.mpr (haw.trans hxh))) hl.le,
    mul_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr hm)]

theorem exp_right (ha : a < b) (hx : b < x) :
    Real.exp (step a b x) = 1 - (b - a) * (1 / (x - a)) := by
  have hv := sub_pos.mpr (ha.trans hx)
  rw [step,← neg_sub x a,← neg_sub x b,change_neg,changeLog,Real.exp_sub,
    Real.exp_log (sub_pos.mpr hx),Real.exp_log hv]
  field_simp
  ring

theorem exp_left {r : ℝ} (hr : 0 < r) (hra : r < a) (ha : a < b) :
    1 - (b - a) * (1 / (a - r) - 1 / a) < Real.exp (step a b 0 - step a b r) := by
  have hv := sub_pos.mpr hra
  have hu := sub_pos.mpr (hra.trans ha)
  have h₀ := hr.trans hra
  have h₁ := h₀.trans ha
  rw [Real.exp_sub,step,step,changeLog,changeLog,sub_zero,sub_zero,
    Real.exp_sub,Real.exp_sub,Real.exp_log h₀,Real.exp_log h₁,
    Real.exp_log hv,Real.exp_log hu]
  field_simp
  linarith only [mul_pos hr (sq_pos_of_pos (sub_pos.mpr ha))]

end
end
end SPR.N9.Minor

