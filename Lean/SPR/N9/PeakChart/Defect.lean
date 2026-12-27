import SPR.N9.PeakChart.Opposite

/-!
# A scalar high-root bound with both low gaps

Each of the two low pairs loses a strictly positive pole residue.
The high pair pays an additional positive amount. Its effect cannot
be inferred from the sign of the linear coefficient alone.
-/

noncomputable section
namespace SPR.N9.PeakChart

variable {a b c x r s R P H L I h : ℝ}

theorem peel (hr : r < c) (hs : c < s) :
    (x - r) * (x - s) < (x - c) * (x - (r + s - c)) := by
  linarith only [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs)]

theorem reduced (hr : r < c) (hc : c < s) (hs : s < x)
    (hR : R < H) (hH : H < P) (hP : P < x) (hh : h < x)
    (he : x * (x - c) * (x - L) * (x - H) * (x - I) <
      (x - r) * (x - s) * (x - h) * (x - R) * (x - P)) :
    x * (x - L) * (x - I) <
      (x - h) * (x - (r + s - c)) * (x - (R + P - H)) := by
  have ha := peel (x := x) hr hc
  have hb := peel (x := x) hR hH
  have hu := mul_pos (sub_pos.mpr (hr.trans (hc.trans hs))) (sub_pos.mpr hs)
  have hv := mul_pos (sub_pos.mpr (hR.trans (hH.trans hP))) (sub_pos.mpr hP)
  have hg := mul_lt_mul_of_pos_left (mul_lt_mul ha hb.le hv (hu.trans ha).le)
    (sub_pos.mpr hh)
  apply lt_of_mul_lt_mul_left _ (mul_pos
    (sub_pos.mpr (hc.trans hs)) (sub_pos.mpr (hH.trans hP))).le
  linarith only [he,hg]

/-- Exact charge to the right of the weak root h. -/
theorem defect (hx : 0 < x) (hu : h < x)
    (he : x * (x - L) * (x - I) < (x - h) * (x - a) * (x - b)) :
    h + a + b + (h - L) * (h - I) / (x - h) < L + I + a * b / x := by
  have hd := sub_pos.mpr hu
  field_simp
  linarith only [he]

/-- An affine bound suffices when the product of the high gaps
dominates the product of the low shifts. -/
theorem large_gap (hx : 0 < x) (hh : 0 < h) (hu : h < x) (hl : L < h) (hi : I < h)
    (he : x * (x - L) * (x - I) < (x - h) * (x - a) * (x - b))
    (ha : a * b ≤ (h - L) * (h - I)) : h + a + b < L + I := by
  have hp := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hi)
  have hs := div_lt_div_of_pos_left hp (sub_pos.mpr hu) (sub_lt_self x hh)
  linarith only [defect hx hu he,hs,div_le_div_of_nonneg_right ha hx.le]

end SPR.N9.PeakChart
end
