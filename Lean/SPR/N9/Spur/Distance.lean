import SPR.N9.Spur.Costs

/-!
# Eliminating the constant term before bounding the early root distance
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

namespace Distance

variable {a b r d v e O : ℝ}

def denom (a b r v : ℝ) := (v - r) * (a + b + r) - a * b

theorem clear (hb : 0 < b) (hr : 0 < r) (hs : a + r < v) :
    a * v < denom a b r v := by
  unfold denom
  linarith only [mul_pos (add_pos hb hr) (sub_pos.mpr hs)]

theorem fence (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : a + r < v)
    (hf : d * denom a b r v ≤ a * b * v) : d < b := by
  have h := clear hb hr hs
  apply lt_of_mul_lt_mul_right _ ((mul_pos ha ((add_pos ha hr).trans hs)).trans h).le
  linarith only [hf,mul_lt_mul_of_pos_left h hb]

theorem step (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 2 * (a + r) < v)
    (hf : d * denom a b r v ≤ a * b * v) :
    d * (v + b) < b * (v - r) := by
  have hv := (mul_pos zero_lt_two (add_pos ha hr)).trans hs
  have he : a + r < v := by linarith
  have h₁ := (mul_pos ha hv).trans (clear hb hr he)
  apply lt_of_mul_lt_mul_right _ h₁.le
  have h₂ := mul_le_mul_of_nonneg_right hf (add_pos hv hb).le
  unfold denom at h₂ ⊢
  have hw : 0 < v * (v - 2 * (a + r)) + r * (a + r) :=
    add_pos (mul_pos hv (sub_pos.mpr hs)) (mul_pos hr (add_pos ha hr))
  linarith only [h₂,mul_pos (mul_pos hb (add_pos hb hr)) hw]

theorem spread (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hab : b < a)
    (hs : a + r < v) (hf : d * denom a b r v ≤ a * b * v) (ho : a + b - d ≤ O) :
    2 * (a + r) * (v - (a + r)) * d ≤ a * v * (O - d) := by
  have hv := (add_pos ha hr).trans hs
  have hd := (mul_pos ha hv).trans (clear hb hr hs)
  have ht := add_nonneg (mul_nonneg (mul_pos zero_lt_two (add_pos ha hr)).le
    (sub_pos.mpr hs).le) (mul_pos zero_lt_two (mul_pos ha hv)).le
  have he := mul_nonneg (sub_pos.mpr hab).le (add_nonneg (mul_pos ha hb).le
    (mul_pos (sub_pos.mpr (by linarith only [hs,ha] : r < v))
      (add_pos (sub_pos.mpr hab) hr)).le)
  have h₁ := mul_le_mul_of_nonneg_left ho (mul_pos (mul_pos ha hv) hd).le
  have h₂ := mul_le_mul_of_nonneg_right hf ht
  apply le_of_mul_le_mul_right _ hd
  unfold denom at h₁ h₂ ⊢
  linarith only [h₁,h₂,mul_nonneg (mul_pos ha hv).le he]

end Distance

end
end SPR.N9.Spur

