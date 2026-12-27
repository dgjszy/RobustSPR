import SPR.N9.Rebate.Loss

/-!
# Removing the first upper odd root from the amplitude estimate
-/
namespace SPR.N9.Rebate
noncomputable section

theorem allowance {M r y x Z p : ℝ}
    (hm : 0 ≤ M) (hr : 0 < r) (hy : r < y) (hx : y < x) (hu : x < 1)
    (hz : 0 < Z) (hc : 1 / (1 - y) + M ≤ 1 / Z)
    (hp : p < r / y * (x + Z) / (1 + x - y)) :
    p < r / y * cap M (1 - y) := by
  have hd := sub_pos.mpr (hx.trans hu)
  have hc' : Z ≤ (1 - y) / (1 + M * (1 - y)) := by
    rw [le_div_iff₀ (by positivity)]
    field_simp at hc
    linarith only [hc]
  have ht := hc'.trans (div_le_self hd.le (le_add_of_nonneg_right (mul_nonneg hm hd.le)))
  rw [mul_div_assoc] at hp
  refine hp.trans_le (mul_le_mul_of_nonneg_left ?_ (div_pos hr (hr.trans hy)).le)
  have h₁ : 0 < 1 + x - y := by linarith only [hx]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (add_le_add_right hc' 1) (add_pos one_pos hd).le)
  rw [div_le_div_iff₀ h₁ (add_pos one_pos hd)]
  linarith only [mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr ht)]

end
end SPR.N9.Rebate
