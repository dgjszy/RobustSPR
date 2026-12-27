import Mathlib.Tactic

/-!
# The exact intercept of a two-root quotient
-/

namespace SPR.N9.Secant

noncomputable section

variable {x y a b k : ℝ}

/-- The value at zero of the line joining prescribed readings X and Y. -/
def cut (x y X Y : ℝ) := (y * X - x * Y) / (y - x)

/-- A single rational function covers the two numerator factors, the
two denominator factors and the high pair in the comparison. -/
def pair (a b k t : ℝ) := (1 - a * t) * (1 - b * t) / (1 - k * t)

theorem top {m X Y U V : ℝ} (hx : 0 < x) (h : x < y)
    (hm : 0 < m) (he : X = m * U) (hl : m * V < Y) (hu : cut x y U V < 1) :
    cut x y X Y < m := by
  rw [cut,div_lt_iff₀ (sub_pos.mpr h)] at hu ⊢
  rw [he]
  linarith only [mul_lt_mul_of_pos_left hl hx,mul_lt_mul_of_pos_left hu hm]

theorem cancellation {A B X Y c : ℝ} (hx : 0 < x) (h : x < y)
    (hc : 0 < c) (ht : Y < X) :
    cut x y A B < cut x y (A + c * x * X) (B + c * y * Y) := by
  apply div_lt_div_of_pos_right _ (sub_pos.mpr h)
  linarith only [mul_pos (mul_pos (mul_pos hc hx) (hx.trans h)) (sub_pos.mpr ht)]

theorem pair_cut (h : x < y) (hk : k * x < 1) (hl : k * y < 1) :
    1 - cut x y (pair a b k x) (pair a b k y) =
      x * y * (k - a) * (k - b) / ((1 - k * x) * (1 - k * y)) := by
  have ht := sub_pos.mpr h
  have h₁ := sub_pos.mpr hk
  have h₂ := sub_pos.mpr hl
  have U : pair a b k x * (1 - k * x) = (1 - a*x)*(1 - b*x) :=
    div_mul_cancel₀ _ h₁.ne'
  have V : pair a b k y * (1 - k * y) = (1 - a*y)*(1 - b*y) :=
    div_mul_cancel₀ _ h₂.ne'
  rw [eq_div_iff (mul_pos h₁ h₂).ne']
  apply mul_right_cancel₀ ht.ne'
  rw [mul_right_comm (1-_) _ (y-x),sub_mul,one_mul,cut,div_mul_cancel₀ _ ht.ne']
  linear_combination -y*(1-k*y)*U + x*(1-k*x)*V

theorem high (hx : 0 < x) (h : x < y) (hk : k * x < 1) (hl : k * y < 1)
    (ha : a < k) (hb : b < k) : cut x y (pair a b k x) (pair a b k y) < 1 := by
  rw [← sub_pos,pair_cut h hk hl]
  exact div_pos (mul_pos (mul_pos (mul_pos hx (hx.trans h)) (sub_pos.mpr ha))
    (sub_pos.mpr hb)) (mul_pos (sub_pos.mpr hk) (sub_pos.mpr hl))

theorem split (a b : ℝ) (hk : k * x < 1) :
    pair a b k x = 1 - b * x + (k - a) * x * ((1 - b * x) / (1 - k * x)) := by
  have hp := sub_pos.mpr hk
  rw [pair,← mul_div_assoc,div_eq_iff hp.ne',add_mul,div_mul_cancel₀ _ hp.ne']
  ring

theorem ratio (h : x < y) (hk : k * x < 1) (hl : k * y < 1) (ha : k < a) :
    (1 - a * y) / (1 - k * y) < (1 - a * x) / (1 - k * x) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr hk)]
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr ha)]

end
end SPR.N9.Secant

