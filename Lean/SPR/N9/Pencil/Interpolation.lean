import SPR.N9.Pencil.Close

/-!
# Replace the derivative in the fourth-row correction by two increasing weights
-/

namespace SPR.N9.Pencil

noncomputable section

namespace Correction

variable {x y b t : ℝ}

def low (b x : ℝ) := x * (1-x) / (1+b-2*x)
def weight (t x : ℝ) := x * (1-t) / (1-x*t)
def adjusted (b t x : ℝ) := x / (1-x*t) * (1-b*t + (b-x)^2 / (1+b-2*x))

theorem den (h : x < b) (hb : b < 1) : 0 < 1+b-2*x := by linarith
theorem pos (hx : 0 < x) (h : x < b) (hb : b < 1) (ht : t ≤ 1) :
    0 < 1-x*t := sub_pos.mpr ((mul_le_of_le_one_right hx.le ht).trans_lt (h.trans hb))

theorem blend (hx : 0 < x) (h : x < b) (hb : b < 1) (ht : t ≤ 1) :
    adjusted b t x = (1-weight t x)*low b x + weight t x*b := by
  unfold adjusted weight low
  have h₁ : 1 - x * (1-t) / (1-x*t) = (1-x)/(1-x*t) := by
    field_simp [(pos hx h hb ht).ne']
    ring
  rw [h₁]
  simp only [div_eq_mul_inv]
  have hs := mul_inv_cancel₀ (den h hb).ne'
  linear_combination x * (1-x*t)⁻¹ * (b-1) * hs

theorem increase (hx : 0 < x) (h : x < y) (hy : y < b) (hb : b < 1) (ht : t ≤ 1) :
    adjusted b t x < adjusted b t y := by
  have h₀ := hx.trans h
  have h₁ := h.trans hy
  have h₂ := hy.trans hb
  have hd := den h₁ hb
  have he := den hy hb
  have hp := pos hx h₁ hb ht
  have hq := pos h₀ hy hb ht
  have hl : low b x < low b y := by
    have hr : (1-x)/(1+b-2*x) < (1-y)/(1+b-2*y) := by
      rw [div_lt_div_iff₀ hd he]
      linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hb)]
    unfold low
    rw [mul_div_assoc,mul_div_assoc]
    exact (mul_lt_mul_of_pos_left hr hx).trans
      (mul_lt_mul_of_pos_right h (div_pos (sub_pos.mpr h₂) he))
  have hu : low b y < b := by
    refine lt_trans ?_ hy
    rw [low,div_lt_iff₀ he]
    linarith only [mul_pos h₀ (sub_pos.mpr hy)]
  have hw : weight t x ≤ weight t y := by
    rw [weight,weight,div_le_div_iff₀ hp hq]
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr ht)]
  have hw' : weight t x < 1 := by
    rw [weight,div_lt_one hp]
    linarith only [h,h₂]
  rw [blend hx h₁ hb ht,blend h₀ hy hb ht]
  linarith only [mul_pos (sub_pos.mpr hw') (sub_pos.mpr hl),
    mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hu.le)]

end Correction
end
end SPR.N9.Pencil

