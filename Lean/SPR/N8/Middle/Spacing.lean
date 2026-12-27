import SPR.N8.Middle.Width

/-!
# Spacing forced by two tangencies

Use the divided differences of the reciprocal gaps. The contribution
from the distant roots is controlled by the nearest gap. The same two
identities then give a lower bound for the change in the width's slope.
-/

namespace SPR.N8.Middle

open Polynomial

noncomputable section

/-- Reciprocal gap to a point on the right. -/
def gap (z t : ℝ) := 1 / (z - t)

/-- Distant roots in the differentiated contact identity. -/
def far (y h k w t : ℝ) := gap y t - gap h t + (gap y t - gap k t) + 2 * gap w t

variable {u v x y h k w s : ℝ}

theorem gap_pos (h : u < x) : 0 < gap x u := one_div_pos.mpr (sub_pos.mpr h)

theorem gap_lt (hu : u < x) (h : x < y) : gap y u < gap x u :=
  one_div_lt_one_div_of_lt (sub_pos.mpr hu) (sub_lt_sub_right h _)

theorem change (huv : u < v) (hv : v < x) :
    gap x v - gap x u = (v-u) * (gap x u * gap x v) := by
  have hu := sub_pos.mpr (huv.trans hv)
  have he := sub_pos.mpr hv
  unfold gap
  field_simp
  ring

theorem difference (huv : u < v) (hv : v < x) (hxy : x < y) (hyh : y < h) :
    (gap y v - gap h v) - (gap y u - gap h u) ≤
      (v-u) * (gap x u * (gap y v - gap h v) + gap x v * (gap y u - gap h u)) := by
  have hvy := hv.trans hxy
  calc
    _ = (v-u) * (gap y u * (gap y v - gap h v) + gap h v * (gap y u - gap h u)) := by
      linarith only [change huv hvy,change huv (hvy.trans hyh)]
    _ ≤ _ := by
      have hu := huv.trans hv
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (gap_lt hu hxy).le (sub_nonneg.mpr (gap_lt hvy hyh).le))
        (mul_le_mul_of_nonneg_right (gap_lt hv (hxy.trans hyh)).le
          (sub_nonneg.mpr (gap_lt (huv.trans hvy) hyh).le))) (sub_nonneg.mpr huv.le)

private theorem far_pos (hy : u < y) (hyh : y < h) (hyk : y < k) (hyw : y < w) :
    0 < far y h k w u :=
  add_pos (add_pos (sub_pos.mpr (gap_lt hy hyh)) (sub_pos.mpr (gap_lt hy hyk)))
    (mul_pos two_pos (gap_pos (hy.trans hyw)))

private theorem far_change (huv : u < v) (hv : v < x) (hxy : x < y)
    (hyh : y < h) (hyk : y < k) (hyw : y < w) :
    far y h k w v - far y h k w u ≤
      (v-u) * (gap x u * far y h k w v + gap x v * far y h k w u) := by
  have hw := hv.trans (hxy.trans hyw)
  have h₁ := mul_le_mul_of_nonneg_right (gap_lt (huv.trans hv) (hxy.trans hyw)).le
    (gap_pos hw).le
  have h₂ := mul_pos (gap_pos hv) (gap_pos (huv.trans hw))
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans (le_add_of_nonneg_right h₂.le))
    (sub_nonneg.mpr huv.le)
  unfold far
  linarith only [change huv hw,h₃,difference huv hv hxy hyh,difference huv hv hxy hyk]

private theorem cross {a b c d e f i j : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    4*a*b + (a*d + b*c) + e*f < (2*a+c+e+i)*(2*b+d+f+j) := by
  calc
    _ < (2*a+c+e)*(2*b+d+f) := by
      linarith only [mul_pos ha hd,mul_pos hb hc,mul_pos hc hd,mul_pos he hd,
        mul_pos hc hf,mul_pos ha hf,mul_pos hb he]
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_right hi) (le_add_of_nonneg_right hj)
      (by positivity) (by positivity)

/-- Spacing with an arbitrary positive pair of distant contributions.
This also applies to a residual with just one extra linear pole. -/
theorem spacing_of_change {E : ℝ[X]} (hE : Width E)
    (hu : 0 < u) (huv : u < v) (hvs : v < s) (hsx : s < x)
    {c d : ℝ} (h₁ : 0 < c) (h₂ : 0 < d)
    (hcd : d - c ≤ (v - u) * (gap x u * d + gap x v * c))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b - a ≤ (v - u) * (a * b))
    (eu : gap s u = 2 * gap x u + c + a + slope E u)
    (ev : gap s v = 2 * gap x v + d + b + slope E v) :
    2 * u < 3 * (x-v) ∧ x-v < 2 * (x-s) := by
  have hv := hu.trans huv
  have hx := hvs.trans hsx
  have h₃ := hE.slope_nonneg hu
  have h₄ := hE.slope_nonneg hv
  have h₅ := cross (gap_pos (huv.trans hx)) (gap_pos hx) h₁ h₂ ha hb h₃ h₄
  rw [← eu,← ev] at h₅
  have hc := mul_lt_mul_of_pos_left h₅ (sub_pos.mpr huv)
  have hd : (v-u)*(2*(gap x u * gap x v)) < slope E v - slope E u := by
    linarith only [hc,change huv hvs,change huv hx,ev,eu,hab,hcd]
  have hl := hd.trans_le (hE.slope_change hu huv)
  rw [mul_comm 3, mul_div_assoc, mul_lt_mul_iff_right₀ (sub_pos.mpr huv)] at hl
  have hxu := sub_pos.mpr (huv.trans hx)
  have hxv := sub_pos.mpr hx
  have hsv := sub_pos.mpr hvs
  constructor
  · unfold gap at hl
    field_simp at hl
    by_contra! hn
    have hm : x-u < v := by linarith
    linarith only [hl,mul_lt_mul_of_pos_right hm hxv,mul_le_mul_of_nonneg_left hn hv.le]
  · have hh : 2 * gap x v < gap s v := by linarith only [ev,h₂,hb,h₄]
    unfold gap at hh
    field_simp at hh
    linarith only [hh]

/-- Two evaluations of the same differentiated identity. -/
theorem spacing {E : ℝ[X]} (hE : Width E)
    (hu : 0 < u) (huv : u < v) (hvs : v < s) (hsx : s < x) (hxy : x < y)
    (hyh : y < h) (hyk : y < k) (hyw : y < w)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b - a ≤ (v - u) * (a * b))
    (eu : gap s u = 2 * gap x u + far y h k w u + a + slope E u)
    (ev : gap s v = 2 * gap x v + far y h k w v + b + slope E v) :
    2 * u < 3 * (x-v) ∧ x-v < 2 * (x-s) := by
  have hx := hvs.trans hsx
  have hy := hx.trans hxy
  exact spacing_of_change hE hu huv hvs hsx (far_pos (huv.trans hy) hyh hyk hyw)
    (far_pos hy hyh hyk hyw) (far_change huv hx hxy hyh hyk hyw) ha hb hab eu ev

end
end SPR.N8.Middle
