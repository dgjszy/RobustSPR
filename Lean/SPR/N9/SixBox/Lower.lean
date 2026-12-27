import SPR.N9.SixBox.Angle

/-!
# Replace the true B by any smaller endpoint without letting s vary
-/
namespace SPR.N9.SixBox
noncomputable section

namespace Point
variable (P : Point)

theorem lower {l : ℝ} (w : P.Tests) (hl : l ≤ P.B) :
    l + (1 - l) / (1 + 1 / 2 * P.reserve / (1 - l * P.s)) ≤ P.D := by
  have hs := sub_pos.mpr ((mul_le_mul_of_nonneg_right hl P.sp.le).trans_lt P.bmul)
  have hz := sub_pos.mpr P.bmul
  have ht := sub_pos.mpr P.d1
  have hx := P.reserve_pos w
  have hp : 0 < 1 + 1 / 2 * P.reserve / (1 - l * P.s) := by positivity
  rw [← le_sub_iff_add_le',div_le_iff₀ hp]
  have hk : (1 - P.D) * (1 - l * P.s) ≤ (P.D - l) * (1 / 2 * P.reserve) := by
    apply le_of_mul_le_mul_right _ hz
    have he := mul_lt_mul_of_pos_right (P.allowance w) hs
    have hv := mul_nonneg (sub_nonneg.mpr hl)
      (sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_right P.d1.le P.sp.le P.s1)).le
    linarith only [he,mul_nonneg hv hx.le]
  field_simp
  linarith only [hk]
end Point

end
end SPR.N9.SixBox
