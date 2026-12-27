import Mathlib.Tactic

/-!
# A reciprocal residual as a sum of two increasing prices

Both ratios use the same upper bound for c and the same lower bound
for r / c. The second uses L instead of the normalization root.
-/

noncomputable section
namespace SPR.N9.EarlyCharge

variable {r c e s z L Q S H w i : ℝ}

theorem identity (hr : r < c) (hc : c < s) (hz : s < z) (hl : z < L) :
    (s - c) * (s - e) - (c - r) * (e - r) * ((z - s) / (z - r)) * ((L - s) / (L - r)) =
    ((s - r) * (z - s) * (z - c) / (z - r)) *
      ((s - e) / (z - s) - (c - r) / (z - c) * ((L - e) / (L - r))) := by
  have h₁ := sub_pos.mpr (hr.trans (hc.trans hz))
  have h₂ := sub_pos.mpr ((hr.trans (hc.trans hz)).trans hl)
  have h₃ := sub_pos.mpr (hc.trans hz)
  have h₄ := sub_pos.mpr hz
  field_simp
  ring

theorem reading (hr : r < c) (hc : c < s) (hz : s < z) (hl : z < L) (hp : 0 < S)
    (ht : S * ((s - c) * (s - e) - (c - r) * (e - r) * ((z - s) / (z - r)) * ((L - s) / (L - r))) <
      (s - r) * ((z - s) * (L - s) * H)) :
    (s - e) / (z - s) < (L - s) * H / S +
      ((c - r) * ((L - s) * H / S) + (c - r) / (L - r) * (L - e)) / (z - c) := by
  rw [identity hr hc hz hl] at ht
  have h₁ := sub_pos.mpr (hr.trans (hc.trans hz))
  have h₂ := sub_pos.mpr ((hr.trans (hc.trans hz)).trans hl)
  have h₃ := sub_pos.mpr (hc.trans hz)
  have h₄ := sub_pos.mpr hz
  have h₅ := sub_pos.mpr (hr.trans hc)
  field_simp at ht ⊢
  linarith only [ht]

/-- Increasing the upper root and decreasing the ratio both increase the bound. -/
theorem advance_ratio (hr : r < c) (he : e < z) (hl : z < L)
    (hc : c ≤ w) (hw : w < z) (hq : 0 ≤ Q)
    (hu : i < 1) (ht : i * c ≤ r) (hp : 0 < c) :
    ((c - r) * Q + (c - r) / (L - r) * (L - e)) / (z - c) ≤
      ((w - i * w) * Q + (w - i * w) / (L - i * w) * (L - e)) / (z - w) := by
  have h₀ := hp.trans_le hc
  have h₁ : i * w < w := mul_lt_of_lt_one_left h₀ hu
  have h₂ := sub_pos.mpr (hr.trans ((hc.trans_lt hw).trans hl))
  have h₃ := sub_pos.mpr (h₁.trans (hw.trans hl))
  have h₄ := sub_pos.mpr (he.trans hl)
  have h₅ := sub_nonneg.mpr hr.le
  have hv : c - r ≤ w - i * w := by
    linarith only [ht,mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hc)]
  have ha : (c - r) / (L - r) ≤ (w - i * w) / (L - i * w) := by
    rw [div_le_div_iff₀ h₂ h₃]
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_pos.mpr (hw.trans hl)).le,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu.le))
        (hp.trans ((hc.trans_lt hw).trans hl)).le]
  refine div_le_div₀ ?_ ?_ (sub_pos.mpr hw) (sub_le_sub_left hc z)
  · exact add_nonneg (mul_nonneg (h₅.trans hv) hq)
      (mul_nonneg (div_nonneg (h₅.trans hv) h₃.le) h₄.le)
  · exact add_le_add (mul_le_mul_of_nonneg_right hv hq) (mul_le_mul_of_nonneg_right ha h₄.le)

end SPR.N9.EarlyCharge
end
