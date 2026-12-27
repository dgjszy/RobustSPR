import SPR.N9.TwinFee.First

/-!
# The common odd gain has no pole at a coincident upper payment
-/
namespace SPR.N9.TwinFee
noncomputable section

variable {g b F h k C : ℝ}

/-- The factor on the right works with C = q at k = 0 and with the
coefficient bound from the last two Newton terms at k = 1. -/
theorem maximum (hg : 1 ≤ g) (hb : 0 < b) (hf : g^3 ≤ F) :
    (b + F / g^2) / (1 + b) ≤ F * (g + b) / (g^3 * (1 + b)) := by
  have gp : 0 < g := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hf hb.le]

theorem gain (hg : 1 ≤ g) (hb : 0 < b) (hf : g^3 ≤ F) (hc : 0 ≤ C)
    (hub : C ≤ g * (1 + b) * (1 + 2 * h) * (1 + h) * (1 + k * b)) :
    (b + F / g^2) / (1 + b) * ((g + b) * C) ≤ F * factor g h b k := by
  have gp : 0 < g := by linarith
  have fp := (pow_pos gp 3).trans_le hf
  refine (mul_le_mul (maximum hg hb hf)
    (mul_le_mul_of_nonneg_left hub (by positivity : 0 ≤ g + b))
    (by positivity) (by positivity)).trans_eq ?_
  unfold factor
  field_simp

theorem first_cap (hg : 1 ≤ g) (hb : 0 < b) (hh : 0 ≤ h) :
    g + b ≤ g * (1 + b) * (1 + 2 * h) * (1 + h) * (1 + 0 * b) := by
  have gp : 0 < g := by linarith
  rw [zero_mul,add_zero,mul_one]
  refine le_trans (show g + b ≤ g * (1 + b) by
    linarith only [mul_le_mul_of_nonneg_right hg hb.le]) ?_
  exact (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
    (by positivity : 0 ≤ 2 * h))).trans (le_mul_of_one_le_right
      (by positivity) (le_add_of_nonneg_right hh))

end
end SPR.N9.TwinFee
