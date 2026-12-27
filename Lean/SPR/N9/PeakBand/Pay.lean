import SPR.N9.PeakBand.Low

/-!
# The projected odd displacement and the two low shares

A budget of at most 17s/(12(z+e-R)) suffices in the slow case.
The odd-axis margin is used in exactly one product comparison.
-/

noncomputable section
namespace SPR.N9.PeakBand

variable {a b r R c s e η P z I H : ℝ}

theorem not_paid_at {Q : ℝ} (hq : 0 < Q) (ha : 0 ≤ a) (hr : a < r) (hb : r < b) (hR : b < R)
    (he : R < η) (he' : η < e) (hp : e < P) (hc : R < c) (hc' : c < P)
    (hs : P < s) (hz : s < z) (hi : z < I) (hn : P + R < z)
    (hw : 12 * Q * R * (z + e - R) ≤ 17 * (η * I))
    (h₁ : (c - a) * (η - a) * (I - a) < (r - a) * (s - a) * (z - a) * (Q))
    (h₂ : b * (c - b) * (η - b) * (I - b) <
      (b - r) * (s - b) * (R - b) * (P - b) * (Q))
    (h₃ : 1 ≤ (c - R) / (P - R) + (c - r) / (z - r))
    (h₄ : s ≤ e + (z - e) * ((c - r) / (z - r))) : False := by
  have hr' := ha.trans_lt hr
  have hrR := hb.trans hR
  have hRp := hr'.trans hrR
  have hRc := hc.trans hc'
  have hsp := hRp.trans (hRc.trans hs)
  have hη := hRp.trans he
  have hip := hsp.trans (hz.trans hi)
  have hu := sub_pos.mpr hRc
  have hv := sub_pos.mpr (hrR.trans ((hRc.trans hs).trans hz))
  let Z := s * (Q) * R / (η * I)
  have h₆ := share_a ha hr (hrR.trans hc) (hrR.trans he) (hc'.trans hs) hz hi
    hq h₁
  have h₇ := share_b hr' hb hR he hc hc' hs (hz.trans hi) hq h₂
  refine incompatible (τ := r / R) (Z := Z) hr' hrR hRc hn (he.trans he')
    (hp.trans (hs.trans hz)) (div_mul_cancel₀ _ hv.ne') (div_mul_cancel₀ _ hu.ne')
    (mul_div_cancel₀ _ hRp.ne') ?_ ?_ h₄ ?_ h₃
  · unfold Z
    field_simp
    linarith only [h₆]
  · unfold Z
    field_simp
    linarith only [h₇]
  · unfold Z
    field_simp
    linarith only [hw, mul_le_mul_of_nonneg_left hw hsp.le]

theorem not_paid (ha : 0 ≤ a) (hr : a < r) (hb : r < b) (hR : b < R)
    (he : R < η) (he' : η < e) (hp : e < P) (hc : R < c) (hc' : c < P)
    (hs : P < s) (hz : s < z) (hi : z < I) (hw : e - η < I - z) (hn : P + R < z)
    (h₁ : (c - a) * (η - a) * (I - a) < (r - a) * (s - a) * (z - a) * (17 / 12))
    (h₂ : b * (c - b) * (η - b) * (I - b) <
      (b - r) * (s - b) * (R - b) * (P - b) * (17 / 12))
    (h₃ : 1 ≤ (c - R) / (P - R) + (c - r) / (z - r))
    (h₄ : s ≤ e + (z - e) * ((c - r) / (z - r))) : False := by
  have hRp := ((ha.trans_lt hr).trans hb).trans hR
  have hRc := hc.trans hc'
  have h₅ : R * (z + e - R) < η * I := by
    linarith only [mul_lt_mul_of_pos_left hw hRp,
      mul_pos (sub_pos.mpr he) (sub_pos.mpr (hRc.trans (hs.trans (hz.trans hi))))]
  exact not_paid_at (Q := 17 / 12) (by norm_num) ha hr hb hR he he' hp hc hc'
    hs hz hi hn (by linarith only [h₅]) h₁ h₂ h₃ h₄

end SPR.N9.PeakBand
end
