import SPR.N9.BothValues.Necessary

/-!
# A scalar obstruction to losing the lower-axis price
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


/-- Retain the factor g instead of bounding it by one. -/
theorem tilt_test {z o q m t w b a g j : ℝ} (hz : 0 < z) (ho : 0 < o)
    (hq : o < q) (hm : 0 < m) (ht : m < t) (hw : 0 < w)
    (hb : o < b) (ha : 0 < a) (hg : 0 < g) (hg' : g < 1-w*z)
    (h₁ : (q+z)*o < b*m)
    (h₂ : b*m*(q+z) < a*t*(o+z))
    (h₃ : (1+w*t)*(1+w*o) < j*g*(1+w*m)*(1+w*q))
    (h₄ : a*min 1 j < o) : 1 ≤ j := by
  by_contra! hj
  rw [min_eq_right hj.le] at h₄
  have hp := ho.trans hq
  have hs := ho.trans hb
  have hu := hm.trans ht
  have hf : 0 < 1-w*z := hg.trans hg'
  have hg1 : g < 1 := hg'.trans (sub_lt_self _ (mul_pos hw hz))
  have h₅ : (o+z)*(1+w*q) < (q+z)*(1+w*o) := by
    linarith only [mul_pos (sub_pos.mpr hq) hf]
  have h₆ : 1 < j*g*((1+w*q)/(1+w*o)) := by
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+w*m by positivity)
    linarith only [h₃,mul_pos (mul_pos hw (sub_pos.mpr ht))
      (show 0 < 1+w*o by positivity)]
  have h₇ : b*m < a*j*t*g := by
    have h₈ : b*m < a*t*((1+w*o)/(1+w*q)) := by
      rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
      apply lt_of_mul_lt_mul_left _ (add_pos hp hz).le
      linarith only [mul_lt_mul_of_pos_right h₂ (show 0 < 1+w*q by positivity),
        mul_lt_mul_of_pos_left h₅ (mul_pos ha hu)]
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at h₆
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)] at h₈
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+w*q by positivity)
    linarith only [h₈,mul_lt_mul_of_pos_left h₆ (mul_pos ha hu)]
  have h₉ : q+z < t*(1-w*z) := by
    apply lt_of_mul_lt_mul_right _ ho.le
    linarith only [h₁,h₇,mul_lt_mul_of_pos_right h₄ (mul_pos hu hg),
      mul_lt_mul_of_pos_right hg' (mul_pos hu ho)]
  have h₁₀ : (1+w*t)*(1+w*o) < (1+w*m)*(1+w*q) := by
    have h := mul_lt_of_lt_one_left hg hj
    linarith only [h₃,mul_lt_mul_of_pos_right (h.trans hg1)
      (show 0 < (1+w*m)*(1+w*q) by positivity)]
  have h₁₁ : (t-m)*(1+w*o) < (q-o)*(1+w*m) := by
    apply lt_of_mul_lt_mul_left _ hw.le
    linarith only [h₁₀]
  have target : t*(o+z)*(1+w*m)*(1+w*q) < m*(q+z)*(1+w*t)*(1+w*o) := by
    linarith only [mul_lt_mul_of_pos_left h₁₁ (add_pos hp hz),
      mul_lt_mul_of_pos_right h₉ (mul_pos (sub_pos.mpr hq)
        (show 0 < 1+w*m by positivity))]
  have h₁₂ : b < a*j*g := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ t*(o+z)*(1+w*m)*(1+w*q) by positivity)
    linarith only [mul_lt_mul_of_pos_left target hs,
      mul_lt_mul_of_pos_right h₂ (show 0 < (1+w*t)*(1+w*o) by positivity),
      mul_lt_mul_of_pos_left h₃ (show 0 < a*t*(o+z) by positivity)]
  linarith only [h₁₂,hb,mul_lt_mul_of_pos_right h₄ hg,mul_lt_of_lt_one_right ho hg1]

end
end SPR.N9.BothValues
