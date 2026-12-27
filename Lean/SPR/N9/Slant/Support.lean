import SPR.N9.Slant.Scalar
import SPR.N8.Slope.Major
import SPR.N8.Slope.Factors

/-!
# A single tilted support on both sides of the slope split
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

variable {h t w s e : ℝ}

theorem minor_first (hh : 0 < h) (ht : 0 < t) (hw : 0 < w) (he : 0 ≤ e)
    (hc : 0 < 1 - (t + e) * h) (hg : 0 < s - t + w) :
    (1 - (t + e) * h) * (1 - (s - e) * h + support t w (s - e) * h ^ 2) ≤
      (1 - t * h) * (1 - s * h / 2) ^ 2 := by
  let g := s - t + w
  have hp : 0 < g := hg
  calc
    _ ≤ (1 - (t + e) * h) * (1 - (s - e) * h + support t w (s - e) * h ^ 2) +
        h ^ 2 * ((1 - (t + e) * h) * (g * (t + (2 * t + w) / 3) / 2 +
          ((g + (2 * t + w) / 3 - w) / 2 - e) ^ 2)+
          h * e * (s / 2 - t - e) ^ 2) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by unfold g support; ring

variable {b r : ℝ}

theorem major_first (ht : 0 < t) (hw : 0 < w) (hb : t ≤ b)
    (hc : 0 < 1 - t * h) (hg : 0 < s - t + w) (hd : s ^ 2 / 4 ≤ r)
    (hl : t - w + h * (r + t * w) < s) (hw' : w < t) :
    (1 - t * h) * (1 - (s + b - t) * h + support t w (s + b - t) * h ^ 2) ≤
      (1 - b * h) * (1 - s * h + r * h ^ 2) := by
  have hh : support t w (s + b - t) ≤ SPR.N8.Slope.support t w (s + b - t) := by
    unfold support SPR.N8.Slope.support
    linarith only [mul_nonneg (sub_pos.mpr hw').le hg.le,
      mul_nonneg (sub_pos.mpr hw').le (sub_nonneg.mpr hb),sq_nonneg (t - w)]
  linarith only [SPR.N8.Slope.major_first ht hw hb hc hg hd hl,
    mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hh)) (sq_nonneg h)]

end
end SPR.N9.Slant

