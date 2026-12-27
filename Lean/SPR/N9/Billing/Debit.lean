import SPR.N9.Billing.Skew

/-!
# The unused portion of the probe pays for a negative price
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


theorem debit_bound : (1 - S.m) * S.debit ≤ S.m := by
  rw [debit]
  rcases le_total S.r S.V with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero,mul_zero]
    exact S.mp.le
  rw [max_eq_right (sub_nonneg.mpr h)]
  have hx : 0 ≤ 2 * S.x - 1 := by
    apply nonneg_of_mul_nonneg_right _ S.Vp
    linarith only [h,S.r_bound]
  have hc : 2 * S.x * S.δ * (S.r - S.V) ≤ (2 * S.x - 1) * S.c := by
    linarith only [mul_le_mul_of_nonneg_left (S.δr.trans S.T_cost) hx,
      mul_le_mul_of_nonneg_left S.r_bound S.δp.le]
  have h₁ : (1 - S.m) * 4 * (2 * S.x - 1) * S.c ≤ 2 * S.x * S.m := by
    rw [c,← mul_div_assoc,div_le_iff₀ (add_pos one_pos (mul_pos (by norm_num) S.xp))]
    have hw : 0 ≤ 8 * S.x ^ 3 - 2 * S.x ^ 2 - 7 * S.x + 4 := by
      have hz : 0 ≤ S.x - 1 / 2 := by linarith only [hx]
      linarith only [pow_nonneg hz 3,sq_nonneg (6 * (S.x - 1 / 2) - 1),sq_nonneg (S.x - 1 / 2)]
    have ht := mul_nonneg S.mp.le hw
    rw [← S.xm] at ht ⊢
    linarith only [ht]
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) S.xp)
  linarith only [h₁,mul_le_mul_of_nonneg_left hc (sub_pos.mpr S.m1).le]

theorem gain_linear : S.m * (S.r - (1 - S.m) * S.V) ≤ (1 - S.m) * S.gain := by
  have h₀ := sub_pos.mpr S.m1
  rcases S.rn.eq_or_lt with h|h
  · have he : S.debit = 0 := by
      rw [debit,← h,max_eq_left (sub_nonpos.mpr S.Vp.le),mul_zero]
    rw [gain,he,← h]
    linarith only [mul_pos h₀ (mul_pos S.mp S.pp)]
  have hp := S.first_loss h
  have h₁ := pos_of_mul_pos_right (h.trans hp) S.zp.le
  have h₂ : S.r ≤ S.p * (1 - S.m) - S.n := hp.le.trans
    (mul_le_of_le_one_left h₁.le (sub_le_self _ (mul_pos S.Bp S.Vp).le))
  rw [gain]
  linarith only [mul_le_mul_of_nonneg_left h₂ S.mp.le,
    mul_le_mul_of_nonneg_left S.debit_bound S.np.le]

theorem gain_nonneg (hp : S.V ≤ S.p) : 0 ≤ S.gain := by
  rcases le_total S.r S.V with h|h
  · rw [gain,debit,max_eq_left (sub_nonpos.mpr h),mul_zero,mul_zero,sub_zero]
    exact mul_nonneg S.mp.le (sub_nonneg.mpr hp)
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr S.m1)
  apply le_trans _ S.gain_linear
  exact mul_nonneg S.mp.le (by linarith only [h,mul_pos S.mp S.Vp])

end Site

end
end SPR.N9.Billing

