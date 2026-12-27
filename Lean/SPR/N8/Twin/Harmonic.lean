import SPR.N8.Twin.Parameters

/-!
# From three reciprocal gaps to a product bound

A tangent inequality for translation moves all three gaps back to
the same origin. The cubic comparison needs only sums of squares.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

private theorem amgm {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x + y + z ≤ 3) : x * y * z ≤ 1 := by
  have ha : (x+y)^2 ≤ (3-z)^2 :=
    pow_le_pow_left₀ (add_pos hx hy).le (by linarith only [h]) _
  have hb : 0 ≤ 4-z := by linarith only [h,hx,hy]
  linarith only [mul_le_mul_of_nonneg_right ha hz.le,
    mul_nonneg (sq_nonneg (x-y)) hz.le,mul_nonneg (sq_nonneg (1-z)) hb]

private theorem translate {g t a : ℝ} (ht : 0 < t) (hg : t < g) (ha : 0 < a) :
    (t + a) / g ≤ (t + a ^ 2 * (1 / (g - t))) / (t + a) := by
  have h := sub_pos.mpr hg
  have hp := ht.trans hg
  field_simp
  linarith only [mul_nonneg ht.le (sq_nonneg (g-t-a))]

theorem harmonic {g j n t a : ℝ} (ht : 0 < t) (hg : t < g) (hj : t < j) (hn : t < n)
    (ha : 0 < a) (h : 1 / (g - t) + 1 / (j - t) + 1 / (n - t) ≤ 3 / a) :
    (t + a) ^ 3 ≤ g * j * n := by
  have h₁ := translate ht hg ha
  have h₂ := translate ht hj ha
  have h₃ := translate ht hn ha
  have h₄ := mul_le_mul_of_nonneg_left h (sq_nonneg a)
  rw [show a^2*(3/a) = 3*a by field_simp] at h₄
  have hm : (t+a)/g+(t+a)/j+(t+a)/n ≤ 3 := by
    refine le_trans (add_le_add (add_le_add h₁ h₂) h₃) ?_
    rw [← add_div,← add_div,div_le_iff₀ (add_pos ht ha)]
    linarith only [h₄]
  have hg' := ht.trans hg
  have hj' := ht.trans hj
  have hn' := ht.trans hn
  have hh := amgm (by positivity) (by positivity) (by positivity) hm
  field_simp at hh
  linarith only [hh]

theorem radius_bound {g j n t R W : ℝ} (ht : 0 < t) (hg : t < g) (hj : t < j)
    (hn : t < n) (hr : t < R) (hw : 0 < W) (hp : g * j * n < W * R ^ 2)
    (h : 1 / (g - t) + 1 / (j - t) + 1 / (n - t) < 2 / (R - t)) :
    5 * R < 2 * W + 3 * t := by
  have hd := sub_pos.mpr hr
  have ha : 0 < 3*(R-t)/2 := by positivity
  have hb := harmonic ht hg hj hn ha (h.trans_eq (by field_simp)).le
  have hc : 27*(W*R^2) ≤ (W+2*R)^3 := by
    linarith only [mul_nonneg (sq_nonneg (W-R))
      (show 0 ≤ W+8*R by linarith only [hw,ht,hr])]
  by_contra! hh
  have he : W+2*R ≤ 3*(t+3*(R-t)/2) := by linarith only [hh]
  linarith only [hb,hp,hc,pow_le_pow_left₀ (by linarith only [hw,ht,hr]) he 3]

end
end SPR.N8.Twin
