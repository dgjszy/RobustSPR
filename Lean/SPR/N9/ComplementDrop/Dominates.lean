import SPR.N9.ComplementDrop.Balance

/-!
# Strict improvement over the three individual slope bounds
-/
namespace SPR.N9.SlopeDrop
noncomputable section
variable {G g M N : ℝ}

private theorem below_root {x C R : ℝ} (h : x ^ 2 - C * x + R < 0) :
    x < (C + Real.sqrt (C ^ 2 - 4 * R)) / 2 := by
  have he : (x * 2 - C) ^ 2 < C ^ 2 - 4 * R := by linarith only [h]
  rw [lt_div_iff₀ zero_lt_two,← sub_lt_iff_lt_add']
  exact (le_abs_self _).trans_lt (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) he)

theorem dominates (h : Joint G g M N) (hs : Space G g M N) (hg : 1 < g) :
    max g (max (2 * (g - 1) / M) (g * N / (2 * (g - 1)))) < radius g M N := by
  have hu := sub_pos.mpr hg
  have hp := zero_lt_one.trans hg
  have he := mul_pos zero_lt_two hu
  have hv := hs.left
  have hl : 2 * (g - 1) / M < g * N / (2 * (g - 1)) := by
    rw [div_lt_div_iff₀ h.first he]
    linarith only [h.strict]
  have hr : g < g * N / (2 * (g - 1)) := by
    rw [lt_div_iff₀ he]
    exact mul_lt_mul_of_pos_left (sub_pos.mp hs.right) hp
  rw [max_eq_right hl.le,max_eq_right hr.le]
  let r := N / (2 * (g - 1))
  let a := after g N / before g M
  have hu' : 1 < r := (one_lt_div he).mpr (sub_pos.mp hs.right)
  have ha : r < a := by
    dsimp only [r,a]
    rw [div_lt_div_iff₀ he hv]
    unfold after before
    linarith only [h.strict]
  have hd : after g N / 2 = (g - 1) * (r - 1) := by
    dsimp only [r,after]
    field_simp
  rw [mul_div_assoc,radius,show 4 * g * (after g N / before g M) = 4 * (g * a) by
    dsimp only [a]; ring]
  apply below_root
  change (g * r) ^ 2 - (g + a + after g N / 2) * (g * r) + g * a < 0
  rw [hd]
  linarith only [mul_pos hp (mul_pos (sub_pos.mpr hu') (sub_pos.mpr ha))]

end
end SPR.N9.SlopeDrop
