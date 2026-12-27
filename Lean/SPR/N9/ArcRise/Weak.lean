import SPR.N9.ArcPair.Ratio

/-!
# Strict rise relative to the linear part at infinity

A weak interlaced quotient is the difference between a line and a
positive, strictly decreasing sum of two simple poles.
-/
namespace SPR.N9.ArcRise
noncomputable section
open ArcPair

variable {c d r s p q : ℝ}

private theorem residual {t : ℝ} (hr : r < s) (ht : s < t) :
    t - d + s - c + r - weak c d r s t =
      (c - r) * r * (d - r) / (t - r) / (s - r) +
      (s - c) * s * (d - s) / (t - s) / (s - r) := by
  have h₁ := sub_pos.mpr hr
  have h₂ := sub_pos.mpr ht
  have h₃ := sub_pos.mpr (hr.trans ht)
  unfold weak
  field_simp
  ring

/-- The ratio increases strictly, even with the whole linear part retained. -/
theorem weak_rise (hr : 0 < r) (hc : r < c) (hs : c < s) (hd : s < d)
    (hp : d < p) (hq : p < q) :
    (q - d + s - c + r) * weak c d r s p <
      (p - d + s - c + r) * weak c d r s q := by
  have hu := hc.trans hs
  have hv := hd.trans hp
  have hw := hu.trans hv
  have ha := mul_pos (mul_pos (sub_pos.mpr hc) hr) (sub_pos.mpr (hu.trans hd))
  have hb := mul_pos (mul_pos (sub_pos.mpr hs) (hr.trans hu)) (sub_pos.mpr hd)
  have hf := sub_pos.mpr hu
  have ht : p - d + s - c + r - weak c d r s p > 0 := by
    rw [residual hu hv]
    exact add_pos (div_pos (div_pos ha (sub_pos.mpr hw)) hf)
      (div_pos (div_pos hb (sub_pos.mpr hv)) hf)
  have he : q - d + s - c + r - weak c d r s q <
      p - d + s - c + r - weak c d r s p := by
    rw [residual hu (hv.trans hq), residual hu hv]
    exact add_lt_add
      (div_lt_div_of_pos_right (div_lt_div_of_pos_left ha (sub_pos.mpr hw)
        (sub_lt_sub_right hq r)) hf)
      (div_lt_div_of_pos_right (div_lt_div_of_pos_left hb (sub_pos.mpr hv)
        (sub_lt_sub_right hq s)) hf)
  have hz : 0 < p - d + s - c + r := by linarith only [hp, hs, hr]
  linarith only [mul_pos (sub_pos.mpr hq) ht, mul_lt_mul_of_pos_left he hz]

end
end SPR.N9.ArcRise
