import SPR.N9.PolarGap.Price

/-!
# A variable radius retaining the first of the three upper contacts

The two endpoint inequalities guarantee a concave quadratic has the
right sign throughout the interval. Equal endpoints are permitted.
-/
namespace SPR.N9.PolarGap
noncomputable section
open Jet

variable {s R A D x y : ℝ}

def gain (s R A : ℝ) := s*(3*A-R)-5*s^2-A*R

theorem between (h₁ : D ≤ s) (h₂ : s ≤ R) (h₃ : 3 * R ≤ A)
    (h₄ : R * (A + D) ≤ D * (3 * A - 5 * D)) (hr : 0 < R) :
    (R+s)*(A-s+2*s) ≤ 4*s*(A-s) := by
  have a : 0 ≤ gain D R A := by unfold gain; linarith only [h₄]
  have b : 0 ≤ gain R R A := by
    unfold gain
    linarith only [mul_le_mul_of_nonneg_left h₃ hr.le]
  suffices 0 ≤ gain s R A by unfold gain at this; linarith only [this]
  rcases (h₁.trans h₂).eq_or_lt with h|h
  · rwa [h₁.antisymm (h₂.trans h.ge)] at a
  have u := sub_nonneg.mpr h₁
  have v := sub_nonneg.mpr h₂
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
  have c := mul_nonneg v a
  have e := mul_nonneg u b
  unfold gain at *
  linarith only [c,e,mul_nonneg (mul_nonneg u v) (sub_pos.mpr h).le]

/-- The distances may have an arbitrarily large ratio. -/
theorem means (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (h : s ≤ R)
    (hu : x * y ≤ R ^ 2) :
    2/(R+s) ≤ inv (x+s) 0 + inv (y+s) 0 := by
  have hr := hs.trans_le h
  have a := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)
  have b := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x-y))
  unfold inv
  rw [sub_zero,sub_zero]
  field_simp
  by_cases hc : 2*R ≤ x+y
  · linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h),hu]
  have hd : 0 ≤ (x+y)*(2*R-x-y) := mul_nonneg (add_pos hx hy).le (by linarith)
  have ht : 2*x*y ≤ R*(x+y) := by linarith only [hd,sq_nonneg (x-y)]
  linarith only [ht,mul_le_mul_of_nonneg_left (le_of_not_ge hc) hs.le]

end
end SPR.N9.PolarGap
