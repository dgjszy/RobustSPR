import SPR.N9.TwinFee.Constants

/-!
# Keep the additional derivative of the ratio paid by the sixth mark
-/
namespace SPR.N9.TwinFee
noncomputable section

variable {h e g b : ℝ}

theorem displacement (hh : 0 < h) (hg : 1 ≤ g) (hv : h < 1)
    (he : e = (1 - h)^2 / (2 * (g - h) - (g - 1))) :
    0 < e ∧ e < 1 - h ∧ (1 - 2 * h) / (2 * g) ≤ e := by
  have hx := sub_pos.mpr hv
  have hp : 0 < 2 * (g - h) - (g - 1) := by linarith
  have hd : 0 < 2 * g := by linarith
  rw [he]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_lt_iff₀ hp,sq]
    exact mul_lt_mul_of_pos_left (by linarith) hx
  calc
    _ ≤ (1 - h)^2 / (2 * g) := div_le_div_of_nonneg_right (by nlinarith) hd.le
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hp (by linarith)

theorem pole_shift (hb : 0 < b) (hg : 1 ≤ g) (he : 0 ≤ e)
    (het : e < 1) (hl : (1 - 2 * h) / (2 * g) ≤ e) :
    1 + 1 / g + (1 - 2 * h) * (1 / g) / (2 * (1 + b)) ≤
    (1 + b) * (1 / (g + b) + 1 / (1 + b - e)) := by
  have gp : 0 < g := by linarith
  have hv : 0 < 1 + b - e := by linarith
  have hq : 1 / g ≤ (1 + b) * (1 / (g + b)) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hg hb.le]
  have hv₁ : 1 + (1 - 2 * h) * (1 / g) / (2 * (1 + b)) ≤ (1 + b) * (1 / (1 + b - e)) := by
    calc
      _ = 1 + ((1 - 2 * h) / (2 * g)) / (1 + b) := by field_simp
      _ ≤ 1 + e / (1 + b - e) := by
        gcongr
        exact sub_le_self _ he
      _ = _ := by field_simp; ring
  linarith only [hv₁,hq]

end
end SPR.N9.TwinFee
