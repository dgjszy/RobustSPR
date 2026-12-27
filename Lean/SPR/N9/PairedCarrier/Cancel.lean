import SPR.N9.PairedCarrier.Powers

/-!
# A scalar cancellation with one strict comparison

Use the same positive multiplier at x for the three terms.
The estimate at the first mark can be non-strict.
-/
namespace SPR.N9.PairedCarrier
noncomputable section
variable {a b c x y z L H F R S w u v m k : ℝ}

theorem cancel (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hl : 0 < L)
    (hk : 0 < k) (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (hw : 0 < w) (hw' : w < 1)
    (hr : x / y ≤ R) (hs : x / z ≤ S)
    (hh : H < (k * u + k * v / L) * b)
    (hf : a * (k * F) / x ≤ (1 - w) * (H / y) + w * (c * (k * m) / z)) :
    F < ((1 - w) * (b / a * R)) * u + ((1 - w) * (b / a * R)) / L * v +
      (w * (c / a * S)) * m := by
  have hd := sub_pos.mpr hw'
  have h₁ := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hh hy) hd
  have h₂ := hf.trans_lt (add_lt_add_left h₁ _)
  apply lt_of_mul_lt_mul_left _ (div_pos (mul_pos ha hk) hx).le
  calc
    _ = a * (k * F) / x := by ring
    _ < _ := h₂
    _ = (a * k / x) * (((1 - w) * (b / a * (x / y))) * u +
        ((1 - w) * (b / a * (x / y))) / L * v + (w * (c / a * (x / z))) * m) := by
      field_simp
    _ ≤ _ := by
      have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
        (div_pos hb ha).le) hd.le
      have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
        (div_pos hc ha).le) hw.le
      exact mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right h₃ hu.le)
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₃ hl.le) hv.le))
        (mul_le_mul_of_nonneg_right h₄ hm.le)) (div_pos (mul_pos ha hk) hx).le

end
end SPR.N9.PairedCarrier
