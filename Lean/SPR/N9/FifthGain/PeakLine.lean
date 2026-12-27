import SPR.N9.Chord9.Physical

/-!
# Comparing the three intercepts without normalizing the high one

The two low slopes are taken at the same terminal node. The product
of the two inscribed chords is quadratic. Its exact intercept gives
an estimate for the gain, even when that gain exceeds one.
-/

noncomputable section
namespace SPR.N9.Chord9
open Secant

variable {a b k x y : ℝ}

/-- A low slope is smaller than its larger root. -/
theorem rate_small (hy : 0 < y) (ha : a < k) (hk : k * y < 1) (hb : b * y < 1) :
    rate y (pair a b k y) < b := by
  rw [rate,div_lt_iff₀ hy,sub_lt_comm,pair,lt_div_iff₀ (sub_pos.mpr hk),mul_comm]
  exact mul_lt_mul_of_pos_right (sub_lt_sub_left (mul_lt_mul_of_pos_right ha hy) _)
    (sub_pos.mpr hb)

theorem product_intercept {X Y U V : ℝ} (hx : 0 < x) (h : x < y)
    (hg : Good y (rate y U)) (hj : Good y (rate y V))
    (hc : 1 < cut x y X U) (hd : 1 < cut x y Y V) :
    1 - rate y U * rate y V * x * y < cut x y (X * Y) (U * V) := by
  have hy := hx.trans h
  have h₁ := low_interior hx h hc
  have h₂ := low_interior hx h hd
  have hh := mul_lt_mul_of_pos_left (mul_lt_mul h₁ h₂.le (hj.before h)
    ((hg.before h).trans h₁).le) hy
  have he := congrArg (fun z : ℝ => z * x)
    (congrArg₂ (· * ·) (rate_eq hy U) (rate_eq hy V))
  rw [cut,lt_div_iff₀ (sub_pos.mpr h)]
  dsimp only at he
  linarith only [hh,he]

/-- If the inverse gain is at most one, the loss is bounded by the
difference of the low and high products. -/
theorem gain_gap {μ u v : ℝ} (hx : 0 < x) (h : x < y)
    (hk : 0 < k) (hy : k * y < 1) (hu : u < k * k) (hv : 0 < v)
    (hm : 0 < μ)
    (hc : 1 - u * x * y < μ * (1 - x * y * v / ((1-k*x)*(1-k*y)))) :
    (1 - μ) * (k * k) < max 0 (u - v) := by
  by_cases hd : 1 < μ
  · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos (sub_neg.mpr hd) (mul_pos hk hk))
      (le_max_left _ _)
  have hx' := sub_pos.mpr ((mul_lt_mul_of_pos_left h hk).trans hy)
  have hy' := sub_pos.mpr hy
  have hp := mul_pos hx (hx.trans h)
  have ht := mul_pos hx' hy'
  have ht' : (1-k*x)*(1-k*y) < μ := by
    have he := mul_pos hm (div_pos (mul_pos hp hv) ht)
    linarith only [hc,he,mul_lt_mul_of_pos_right hu hp,
      mul_pos (mul_pos hk hx) hy',mul_pos (mul_pos hk (hx.trans h)) hx']
  have hf := mul_lt_mul_of_pos_right ht' (div_pos (mul_pos hp hv) ht)
  rw [mul_div_cancel₀ _ ht.ne'] at hf
  have h₁ : 1 - μ < (u-v) * (x*y) := by linarith only [hc,hf]
  have h₂ : 0 < u - v := pos_of_mul_pos_left
    (lt_of_le_of_lt (sub_nonneg.mpr (le_of_not_gt hd)) h₁) hp.le
  have h₃ : x * y * (k*k) < 1 := by
    rw [show x*y*(k*k) = (k*x)*(k*y) by ring]
    exact (mul_lt_of_lt_one_right (mul_pos hk hx) hy).trans (sub_pos.mp hx')
  exact lt_of_lt_of_le ((mul_lt_mul_of_pos_right h₁ (mul_pos hk hk)).trans
    (by rw [mul_assoc]; exact mul_lt_of_lt_one_right h₂ h₃)) (le_max_right _ _)

end SPR.N9.Chord9
end
