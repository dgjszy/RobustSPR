import SPR.N9.PeakBand.Budget

/-!
# Two early shares with no division by the first position

H can be any positive uniform upper bound for the high-root quotient
at the two early contacts.
-/

noncomputable section
namespace SPR.N9.PeakBand

variable {a b r R c s e η P z I H : ℝ}

theorem share_a (ha : 0 ≤ a) (hr : a < r) (hc : r < c) (hη : r < η)
    (hs : c < s) (hz : s < z) (hi : z < I) (hh : 0 < H)
    (hv : (c - a) * (η - a) * (I - a) < (r - a) * (s - a) * (z - a) * H) :
    (c - r) * (η * I) < (z - r) * (s * H) * r := by
  have hr' := ha.trans_lt hr
  have hb := sub_pos.mpr hr
  have he := sub_pos.mpr (hr.trans hη)
  have hm := sub_pos.mpr (hr.trans hc)
  have ht := sub_pos.mpr (hr.trans (hc.trans (hs.trans hz)))
  have hs' := sub_pos.mpr (hr.trans (hc.trans hs))
  have h₁ : (c - a) * (η - a) * I < (r - a) * (s - a) * z * H := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [mul_lt_mul_of_pos_left hv (ha.trans_lt (sub_pos.mp ht)),
      mul_nonneg (mul_nonneg hm.le he.le) (mul_nonneg ha (sub_pos.mpr hi).le)]
  have h₂ : (c - a) * (η * I) < r * (s - a) * z * H := by
    apply lt_of_mul_lt_mul_right _ he.le
    linarith only [mul_lt_mul_of_pos_right h₁ (hr'.trans hη),
      mul_nonneg (mul_nonneg ha (sub_pos.mpr hη).le)
        (mul_pos (mul_pos hs' (ha.trans_lt (sub_pos.mp ht))) hh).le]
  have h₃ : (c - r) * (s - a) * z < (c - a) * (z - r) * s := by
    linarith only [mul_pos (mul_pos hb (sub_pos.mpr hs)) (ha.trans_lt (sub_pos.mp ht)),
      mul_pos (mul_pos hm hr') (sub_pos.mpr hz)]
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [mul_lt_mul_of_pos_left h₂ (sub_pos.mpr hc),
    mul_lt_mul_of_pos_right h₃ (mul_pos hr' hh)]

theorem share_b (hr : 0 < r) (hb : r < b) (hR : b < R) (he : R < η)
    (hc : R < c) (hp : c < P) (hs : P < s) (hi : s < I) (hh : 0 < H)
    (hv : b * (c - b) * (η - b) * (I - b) <
      (b - r) * (s - b) * (R - b) * (P - b) * H) :
    (c - R) * (η * I) < (P - R) * (s * H) * (R - r) := by
  have hbp := hr.trans hb
  have hm := sub_pos.mpr (hR.trans hc)
  have ht := sub_pos.mpr (hR.trans he)
  have hl := sub_pos.mpr ((hR.trans hc).trans hp)
  have hz := sub_pos.mpr (((hR.trans hc).trans hp).trans (hs.trans hi))
  have h₁ : b * (c - b) * (η - b) * I < (b - r) * s * (R - b) * (P - b) * H := by
    apply lt_of_mul_lt_mul_right _ hz.le
    linarith only [mul_lt_mul_of_pos_right hv (hbp.trans (sub_pos.mp hz)),
      mul_pos (mul_pos (mul_pos hbp (sub_pos.mpr hi)) (sub_pos.mpr hb))
        (mul_pos (mul_pos (sub_pos.mpr hR) hl) hh)]
  have h₂ : (c - b) * (η * I) < (R - r) * s * (P - b) * H := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hbp ht).le
    have hu : (b - r) * (R - b) * η < b * (R - r) * (η - b) := by
      linarith only [mul_pos (mul_pos (sub_pos.mpr hR) hr) ht,
        mul_pos (mul_pos hbp (sub_pos.mpr hb)) (sub_pos.mpr he),
        mul_pos (mul_pos hbp (sub_pos.mpr hR)) (sub_pos.mpr he)]
    linarith only [mul_lt_mul_of_pos_right h₁ ((hbp.trans hR).trans he),
      mul_lt_mul_of_pos_right hu (mul_pos (mul_pos (hbp.trans ((sub_pos.mp hl).trans hs)) hl) hh)]
  apply lt_of_mul_lt_mul_left _ hl.le
  linarith only [mul_lt_mul_of_pos_left h₂ (sub_pos.mpr (hc.trans hp)),
    mul_pos (mul_pos (sub_pos.mpr hR) (sub_pos.mpr hp))
      (mul_pos ((hbp.trans hR).trans he) (hbp.trans (sub_pos.mp hz)))]

end SPR.N9.PeakBand
end
