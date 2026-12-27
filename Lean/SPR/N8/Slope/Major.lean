import SPR.N8.Slope.Scalar

/-!
# Bounds when the effective first slope is large
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

variable {h t w b s r : ℝ}

theorem major_first (ht : 0 < t) (hw : 0 < w) (hb : t ≤ b)
    (hc : 0 < 1 - t * h) (hg : 0 < s - t + w) (hd : s ^ 2 / 4 ≤ r)
    (hl : t - w + h * (r + t * w) < s) :
    (1 - t * h) * (1 - (s + b - t) * h + support t w (s + b - t) * h ^ 2) ≤
      (1 - b * h) * (1 - s * h + r * h ^ 2) := by
  have hi : support t w (s+b-t) ≤ r-w*(b-t) := by
    unfold support
    linarith only [hd,mul_pos hg (add_pos ht hw),sq_nonneg (s-t+w)]
  have he : 0 < s-t+w-h*(r+t*w) := by linarith only [hl]
  linarith only [mul_nonneg (mul_nonneg hc.le (sq_nonneg h)) (sub_nonneg.mpr hi),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg h)) he.le]

theorem major_last (ht : 0 < t) (hw : 0 < w) (hb : t ≤ b)
    (hg : 0 < s - t + w) (hd : s ^ 2 / 4 ≤ r) :
    (w + t) * price t w (s + b - t) ≤ (w + b) * (w ^ 2 + s * w + r) := by
  have hp := add_pos hw ht
  have ha := hp.trans_le (add_le_add_right hb w)
  have hi : 0 < (w+b)*(3*w+s+t)-(w+t)^2 := by
    linarith only [mul_pos ha hg,mul_nonneg (sub_nonneg.mpr hb) hp.le,sq_pos_of_pos hp]
  unfold price
  linarith only [mul_pos hg hi,mul_nonneg ha.le (sub_nonneg.mpr hd)]

end
end SPR.N8.Slope
