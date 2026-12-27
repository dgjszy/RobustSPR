import Mathlib.Tactic

/-!
# Direct payment of the first pair by the reversed amplitude
-/
namespace SPR.N9.BCut
noncomputable section

variable {A J b c s p r e g m Z : ℝ}

theorem charge (hr : 0 < r) (he : r < e) (hb : e < b) (hc : b < c)
    (hs : b < s) (hp : b < p) (hg : 0 < g) (hm : 0 < m)
    (h : (1 - b / c) * (-(1 - b / e)) * A <
      J * (1 - b / s) * (1 - b / p) * (-(1 - b / r)))
    (hj : J < m * (r / e * (s * p / c) / g)) :
    g * A < m * (b / (b - e)) * ((s - b) * (p - b) / (c - b)) := by
  have ep := hr.trans he
  have bp := ep.trans hb
  have cp := bp.trans hc
  have sp := bp.trans hs
  have pp := bp.trans hp
  have be := sub_pos.mpr hb
  have cb := sub_pos.mpr hc
  have k := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hj (sub_pos.mpr ((div_lt_one sp).mpr hs)))
    (sub_pos.mpr ((div_lt_one pp).mpr hp)))
    (neg_pos.mpr (sub_neg.mpr ((one_lt_div hr).mpr (he.trans hb))))
  have H := h.trans k
  field_simp at H ⊢
  linarith only [H,mul_pos (mul_pos (mul_pos hm hr) (sub_pos.mpr hs)) (sub_pos.mpr hp)]

theorem tangent (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (hp : 0 < p)
    (hz : s < Z) (hu : p < Z) (h : 1 / c < 1 / s + 1 / p + 1 / b) :
    s * p / c < Z * (2 + Z / b) := by
  have ht := mul_lt_mul hz hu.le hp (hs.trans hz).le
  field_simp at h ⊢
  have h' : (p + s) * b + s * p < Z * (b * 2 + Z) := by
    linarith only [mul_lt_mul_of_pos_right hz hb,mul_lt_mul_of_pos_right hu hb,ht]
  linarith only [h,mul_lt_mul_of_pos_left h' hc]

end
end SPR.N9.BCut
