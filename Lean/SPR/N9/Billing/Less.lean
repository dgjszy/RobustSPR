import SPR.N9.Billing.SmallShare

/-!
# Strict truncation of the low inverse gap
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


theorem no_top (hp : S.V ≤ S.p) (hx : 8 / 9 ≤ S.x) : False := by
  have hm : 64 / 81 ≤ S.m := by nlinarith only [hx,S.xm]
  have ht : S.T * S.V ≤ S.r := (mul_le_of_le_one_right S.Tn S.V1.le).trans S.Tr
  have hk : (S.k - 1) * S.T * S.V ≤ (15 / 4 - 1) * S.r := by
    rw [mul_assoc]
    exact mul_le_mul (sub_le_sub_right S.k_limits.2 1) ht (mul_nonneg S.Tn S.Vp.le)
      (by norm_num)
  have hc : 15 / 4 * (S.r - (1 - S.m) * S.V) ≤ S.gain := by
    apply le_of_mul_le_mul_left _ S.mp
    linarith only [S.gain_linear,mul_le_mul_of_nonneg_right
      (show 15 / 4 * (1 - S.m) ≤ S.m by linarith only [hm]) (S.gain_nonneg hp)]
  linarith only [S.bad hp,hc,hk,mul_le_mul_of_nonneg_right
    (show 15 / 4 * (1 - S.m) ≤ 7 / 4 by linarith only [hm]) S.Vp.le]

/-- Inequality (1376) for the very same pair of first contacts and root data. -/
theorem less : S.p < S.V := by
  by_contra! hp
  rcases le_total S.m (1 / 2) with hm|hm
  · exact S.no_small hp hm
  rcases le_total S.x (8 / 9) with hx|hx
  · exact S.no_middle hp hm hx
  exact S.no_top hp hx

end Site

end
end SPR.N9.Billing

