import SPR.N9.FreeMass.Moved

/-!
# The gain estimate with no square roots in the certificate
-/

noncomputable section
namespace SPR.N9.FreeMass

/-- The elementary minimization reduces to one perfect square. -/
theorem ratio_floor {u w : ℝ} (hw : 0 < w) (hu : w < u) :
    (866:ℝ) / 1000 < (u ^ 2 - u * w + w ^ 2) / (u ^ 2 - w ^ 2) := by
  have hp : 0 < u ^ 2 - w ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hu) (add_pos (hw.trans hu) hw)]
  rw [lt_div_iff₀ hp]
  have hn : 0 < u ^ 2 - u * w + w ^ 2 := by
    linarith only [mul_pos (hw.trans hu) (sub_pos.mpr hu),sq_nonneg w]
  apply lt_of_mul_lt_mul_right _
    (add_pos (show 0 < 866 / 1000 * (u ^ 2 - w ^ 2) by positivity) hn).le
  linarith only [sq_nonneg (u ^ 2 - 4 * u * w + w ^ 2),sq_pos_of_pos hp]

theorem ratio_lt {u w p : ℝ} (hw : 0 < w) (hu : w < u) (hb : w ^ 2 < p * (u - w)) :
    (u ^ 2 - u * w + w ^ 2) / (u ^ 2 - w ^ 2) < (u + p) / (u + w) := by
  have hp := sub_pos.mpr hu
  have hv := hw.trans hu
  rw [show u ^ 2 - w ^ 2 = (u - w) * (u + w) by ring,← div_div]
  apply div_lt_div_of_pos_right _ (add_pos hv hw)
  rw [div_lt_iff₀ hp]
  linarith only [hb]

/-- Offsetting the first root improves the ratio strictly. -/
theorem scaled_lt {u w z i p : ℝ} (hw : 0 < w) (hz : w < z)
    (hi : 0 < i) (hu : i < u) (hp : 0 < p) :
    (u + p) / (u + w) < (i + p) / i * ((u + z - w) / (u + z)) := by
  have hv := hi.trans hu
  have hz' := hw.trans hz
  calc
    _ = ((u + p) / u) * (u / (u + w)) := by field_simp
    _ < _ := by
      apply mul_lt_mul_of_pos_of_nonneg'
      · rw [div_lt_div_iff₀ hv hi]
        linarith only [mul_lt_mul_of_pos_right hu hp]
      · apply le_of_lt
        rw [div_lt_div_iff₀ (add_pos hv hw) (add_pos hv hz')]
        linarith only [mul_pos hw (sub_pos.mpr hz)]
      · positivity
      · positivity


end SPR.N9.FreeMass
end
