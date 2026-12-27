import SPR.N9.ArcPair.Window

/-!
# The intermediate interval by a two-term square-root estimate
-/
namespace SPR.N9.ArcPair.Readings
noncomputable section
variable {Z H G M x y T : ℝ} (R : Readings Z H G x y)
include R

theorem middle (hm : H ≤ 3 * M) (hg : M ≤ G) (ht : H / 2 ≤ T) :
    (T + H) ^ 2 < (T + x) * (T + y) := by
  have hh := R.first_pos
  have hp := sq_pos_of_pos hh
  have h₀ : 0 < T := by linarith only [hh, ht]
  have hu : (4 * H / 7) ^ 2 ≤ H * G := by
    linarith only [hp, mul_le_mul_of_nonneg_left (hm.trans
      (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 3))) hh.le]
  have ha : T + H / 5 ≤ Real.sqrt (T * (T + 4 * H / 7)) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hp, mul_le_mul_of_nonneg_right ht hh.le]
  have hb : 4 * H / 5 ≤ Real.sqrt (2 * (4 * H / 7) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hp]
  refine lt_of_le_of_lt ?_ (R.square (by positivity : 0 < 4 * H / 7) hu h₀.le)
  apply pow_le_pow_left₀ (add_pos h₀ hh).le
  linarith only [ha, hb]

end
end SPR.N9.ArcPair.Readings
