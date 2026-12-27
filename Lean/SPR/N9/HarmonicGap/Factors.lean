import SPR.N9.TwoPoles.Budget

/-!
# Comparing two positive distances to the same outer pole

Both factors are evaluated at h and l. Keeping their denominators
in the comparison saves a factor (l-γ)/(l-x).
-/
namespace SPR.N9.HarmonicGap
noncomputable section
variable {x y h l g q : ℝ}

def shift (x h l g : ℝ) := (g - h) / (l - g) * ((l - x) / (h - x))

theorem step (hx : x ≤ y) (hy : y < h) (hh : h < g) (hg : g < q) (hq : q < l) :
    shift x h l g * ((l - q) / (l - y)) < (q - h) / (h - y) := by
  have hm := hh.trans (hg.trans hq)
  have hl := sub_pos.mpr (hg.trans hq)
  have hp := sub_pos.mpr hq
  have h₁ := sub_pos.mpr hy
  have h₂ := sub_pos.mpr (hx.trans_lt hy)
  have h₃ := sub_pos.mpr (hy.trans hm)
  have h₄ := sub_pos.mpr (hx.trans_lt (hy.trans hm))
  have he : (g - h) / (l - g) < (q - h) / (l - q) := by
    rw [div_lt_div_iff₀ hl hp]
    linarith only [mul_pos (sub_pos.mpr hg) (sub_pos.mpr hm)]
  have hf : (l - x) / (h - x) ≤ (l - y) / (h - y) := by
    rw [div_le_div_iff₀ h₂ h₁]
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_pos.mpr hm).le]
  have hu := mul_lt_mul he hf (div_pos h₄ h₂) (div_pos (sub_pos.mpr (hh.trans hg)) hp).le
  refine (mul_lt_mul_of_pos_right hu (div_pos hp h₃)).trans_eq ?_
  field_simp

theorem decrease {d : ℝ} (hd : d < x) (hx : x < h) (hh : h < l) :
    (l - d) / (l - x) < (h - d) / (h - x) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hx.trans hh)) (sub_pos.mpr hx)]
  linarith only [mul_pos (sub_pos.mpr hd) (sub_pos.mpr hh)]

end
end SPR.N9.HarmonicGap
