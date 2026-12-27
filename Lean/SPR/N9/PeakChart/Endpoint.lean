import Mathlib.Tactic

/-!
# Endpoint propagation of two rational estimates

The first quotient has a positive divided difference after subtracting
the identity. In the second quotient the normalized pole correction
is larger at the earlier point. Both comparisons include a unit cap.
-/

noncomputable section
namespace SPR.N9.PeakChart

def low (r c s e t : ℝ) := (t - r) * (t - s) / ((t - c) * (t - e))
def high (L K h D t : ℝ) := (1 + D / (K - t)) * (L - t) / (h - t)

variable {r c s e v z L K h D : ℝ}

/-- The comparison only needs c and e strictly before v. -/
theorem low_push (hr : r < c) (hs : c < s) (hc : c < v) (he : e < v) (hz : v < z) :
    min 1 (low r c s e v) < low r c s e z := by
  have h₁ : low r c s e v * (v - e) = (v - r) * (v - s) / (v - c) := by
    rw [low,div_mul_eq_div_div,div_mul_cancel₀ _ (sub_pos.mpr he).ne']
  have h₂ : low r c s e z * (z - e) = (z - r) * (z - s) / (z - c) := by
    rw [low,div_mul_eq_div_div,div_mul_cancel₀ _ (sub_pos.mpr (he.trans hz)).ne']
  have h₃ : low r c s e v * (v - e) + (z - v) < low r c s e z * (z - e) := by
    rw [h₁,h₂]
    have hv := sub_pos.mpr hc
    have hx := sub_pos.mpr (hc.trans hz)
    field_simp
    linarith only [mul_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs)) (sub_pos.mpr hz)]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (he.trans hz)).le
  linarith only [h₃,mul_le_mul_of_nonneg_right (min_le_left 1 (low r c s e v))
      (sub_pos.mpr hz).le,
    mul_le_mul_of_nonneg_right (min_le_right 1 (low r c s e v)) (sub_pos.mpr he).le]

theorem high_push (hd : 0 < D) (hz : v < z) (hl : z < L) (hk : L < K) (hh : L < h) :
    min 1 (high L K h D z) < high L K h D v := by
  have h₁ : (L - z) / (K - z) < (L - v) / (K - v) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (hl.trans hk)) (sub_pos.mpr (hz.trans (hl.trans hk)))]
    linarith only [mul_pos (sub_pos.mpr hz) (sub_pos.mpr hk)]
  have he : high L K h D z * (h - z) + (z - v) < high L K h D v * (h - v) := by
    rw [high,high,div_mul_cancel₀ _ (sub_pos.mpr (hl.trans hh)).ne',
      div_mul_cancel₀ _ (sub_pos.mpr (hz.trans (hl.trans hh))).ne']
    have hu := mul_lt_mul_of_pos_left h₁ hd
    rw [add_mul,add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc,mul_div_assoc]
    linarith only [hu]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hz.trans (hl.trans hh))).le
  linarith only [he,mul_le_mul_of_nonneg_right (min_le_left 1 (high L K h D z))
      (sub_pos.mpr hz).le,
    mul_le_mul_of_nonneg_right (min_le_right 1 (high L K h D z)) (sub_pos.mpr (hl.trans hh)).le]

end SPR.N9.PeakChart
end
