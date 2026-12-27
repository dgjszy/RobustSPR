import SPR.N9.Roof.Param

/-!
# Allowing half a unit of the scale in the leading derivative
-/

namespace SPR.N9.Roof

noncomputable section

theorem overcharge {y f h w k b s : ℝ} (hy : 0 < y) (hs' : s ≤ y) (hf : w ≤ f)
    (hw : 0 < w) (hk : 0 < k) (hb : 0 ≤ b) (h₁ : w ^ 2 ≤ f * h)
    (h₂ : 2 * w ≤ f + h) (hs : h ≤ f) (h0 : k ≤ y) :
    (f + h + k * b + s/2) / ((y + f) ^ 2 * (y + h)) ≤ (2 + k / (k + w) * b) / (y + w) ^ 2 := by
  have hp := hw.trans_le hf
  have hg : (y+w)^2 ≤ (y+f)*(y+h) := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hy.le]
  have hx : (f+h+k*b+s/2)/(y+f) ≤ 2+k/(k+w)*b := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ k+w by positivity),
      mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ k+w by positivity),
      mul_nonneg (mul_nonneg hk.le hb)
        (add_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hf)),
      mul_pos hy (show 0 < k+w by positivity)]
  rw [sq, mul_assoc,← div_div]
  exact div_le_div₀ (by positivity) hx (by positivity) hg


end
end SPR.N9.Roof

