import SPR.N9.PeakChart.Third
import SPR.N9.PeakBand.Pay

/-!
# Coupling the two central tests in the same peak chart

The fourth charge is at least one if the high quotient at z is
at most 17/12. The third charge then forces the sum of the two
low shares above one.
-/

noncomputable section
namespace SPR.N9.PeakBand

variable {a b r R c s e η P z I H : ℝ}
variable {L h K D θ : ℝ}

theorem fourth_test (hr : r < c) (hc : c < z) (he : e < z) (hl : z < L)
    (hh : L < h) (hk : L < K) (hd : 0 < D) (hp : 17 / 12 ≤ θ)
    (ht : h - z ≤ (17 / 12) * (L - z))
    (hv : min 1 (θ * PeakChart.high L K h D z) < PeakChart.low r c s e z) :
    s ≤ e + (z - e) * ((c - r) / (z - r)) := by
  have h₀ := sub_pos.mpr hl
  have h₁ : 1 < 1 + D / (K - z) :=
    lt_add_of_pos_right _ (div_pos hd (sub_pos.mpr (hl.trans hk)))
  have h₂ : 1 ≤ θ * PeakChart.high L K h D z := by
    rw [PeakChart.high, ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr (hl.trans hh)), one_mul]
    have hθ : 0 < θ := lt_of_lt_of_le (by norm_num) hp
    linarith only [ht,mul_le_mul_of_nonneg_right hp h₀.le,
      mul_lt_mul_of_pos_left h₁ (mul_pos hθ h₀)]
  rw [min_eq_left h₂,PeakChart.low,one_lt_div
    (mul_pos (sub_pos.mpr hc) (sub_pos.mpr he))] at hv
  rw [← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr (hr.trans hc))]
  linarith only [hv]

theorem third_test_at (hr : 0 < r) (hr' : r < c) (hc : c < P) (hR : R < c)
    (he : e < P) (hs : P < s) (hz : s < z) (hl : z < L) (hh : L < h)
    (ht : h - e ≤ θ * (L - e))
    (hu : θ * s * (z - e) * (L - e) <
      (s - r) * max 1 ((P - R) / (2 * P - c - e)) * (h - e) * (s - e))
    (hv : s ≤ e + (z - e) * ((c - r) / (z - r))) :
    1 ≤ (c - R) / (P - R) + (c - r) / (z - r) := by
  have h₀ := sub_pos.mpr (he.trans (hs.trans hz))
  have h₁ := sub_pos.mpr (hr'.trans (hc.trans hs))
  have h₂ := sub_pos.mpr (he.trans hs)
  have h₃ := sub_pos.mpr ((he.trans (hs.trans hz)).trans (hl.trans hh))
  have h₄ := sub_pos.mpr ((he.trans (hs.trans hz)).trans hl)
  have h₅ := sub_pos.mpr (hR.trans hc)
  have h₆ := sub_pos.mpr hc
  have h₇ := hr.trans (sub_pos.mp h₁)
  have hm : max 1 ((P - R) / (2 * P - c - e)) ≤ (P - R) / (P - c) :=
    max_le ((one_le_div h₆).mpr (sub_le_sub_left hR.le _))
      (div_le_div_of_nonneg_left h₅.le h₆ (by linarith only [he]))
  have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm h₁.le) h₃.le) h₂.le
  have hm' := hu.trans_le hn
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,lt_div_iff₀ h₆] at hm'
  have hx : (P - c) * (z - e) < (P - R) * (s - e) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos h₇ h₃).le
    linarith only [hm',mul_le_mul_of_nonneg_right ht (mul_pos (mul_pos h₇ h₀) h₆).le,
      mul_pos (mul_pos hr h₅) (mul_pos h₃ h₂)]
  rw [← sub_le_iff_le_add',sub_div' h₅.ne',le_div_iff₀
    (sub_pos.mpr ((sub_pos.mp h₁).trans hz))]
  have hz' := sub_pos.mpr ((sub_pos.mp h₁).trans hz)
  field_simp at hv ⊢
  apply le_of_mul_le_mul_left _ h₀
  linarith only [mul_lt_mul_of_pos_right hx hz',mul_le_mul_of_nonneg_left hv h₅.le]

theorem third_test (hr : 0 < r) (hr' : r < c) (hc : c < P) (hR : R < c)
    (he : e < P) (hs : P < s) (hz : s < z) (hl : z < L) (hh : L < h)
    (hp : 17 / 12 ≤ θ) (ht : h - z ≤ (17 / 12) * (L - z))
    (hu : θ * s * (z - e) * (L - e) <
      (s - r) * max 1 ((P - R) / (2 * P - c - e)) * (h - e) * (s - e))
    (hv : s ≤ e + (z - e) * ((c - r) / (z - r))) :
    1 ≤ (c - R) / (P - R) + (c - r) / (z - r) := by
  have hh' : h - e ≤ θ * (L - e) := by
    linarith only [ht,he.trans (hs.trans hz),
      mul_le_mul_of_nonneg_right hp (sub_pos.mpr (he.trans (hs.trans (hz.trans hl)))).le]
  exact third_test_at hr hr' hc hR he hs hz hl hh hh' hu hv

end SPR.N9.PeakBand
end
