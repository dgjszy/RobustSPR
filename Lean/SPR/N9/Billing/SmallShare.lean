import SPR.N9.Billing.Debit
import SPR.N9.Billing.Scalar

/-!
# The large-p case for small and intermediate low shares
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


theorem cX : (1 + 2 * S.x) * S.c = 2 * S.m := by
  have he : 0 < 1 + 2 * S.x := by have := S.xp; positivity
  exact mul_div_cancel₀ _ he.ne'

theorem cost_c : (S.k - 1) * S.T * S.V ≤ (S.k - 1) * S.c * S.V :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left S.T_cost (sub_pos.mpr S.k_limits.1).le) S.Vp.le

theorem bottom_price (hm : S.m ≤ 1 / 2) :
    0 ≤ (1 - S.m) * (7 / 4 - 2 * S.x - (S.k - 1) * S.c) + S.m * (2 * S.x - (1 - S.m)) := by
  have hx : S.x ≤ 5 / 7 := by nlinarith only [hm,S.xm]
  have hc := bottom _ S.xp.le hx
  have hk : coeff S.x = S.k := by rw [coeff,S.xm,k]
  rw [hk,S.xm] at hc
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1 + 2 * S.x by have := S.xp; positivity)
  linarith only [hc,congrArg (fun w => (S.k - 1) * w * (1 - S.m)) S.cX]

theorem no_small (hp : S.V ≤ S.p) (hm : S.m ≤ 1 / 2) : False := by
  have h := sub_pos.mpr S.m1
  have hn := mul_neg_of_pos_of_neg h (S.bad hp)
  have he := mul_nonneg (S.bottom_price hm) S.Vp.le
  have hc := mul_le_mul_of_nonneg_left S.cost_c h.le
  have hr := mul_le_mul_of_nonneg_left S.r_bound (show 0 ≤ 1 - 2 * S.m by linarith only [hm])
  linarith only [hn,he,hc,hr,S.gain_linear]

theorem middle_price (hm : 1 / 2 ≤ S.m) (hx : S.x ≤ 8 / 9) :
    0 ≤ 3 / 4 + S.m - (S.k - 1) * S.c := by
  have h₁ : 7 / 10 ≤ S.x := by nlinarith only [hm,S.xm,S.xp]
  have hc := middle _ h₁ hx
  have hk : coeff S.x = S.k := by rw [coeff,S.xm,k]
  rw [hk,S.xm] at hc
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1 + 2 * S.x by have := S.xp; positivity)
  linarith only [hc,congrArg (fun w => (S.k - 1) * w) S.cX]

theorem no_middle (hp : S.V ≤ S.p) (hm : 1 / 2 ≤ S.m) (hx : S.x ≤ 8 / 9) : False := by
  have he := mul_nonneg (S.middle_price hm hx) S.Vp.le
  have hg := mul_le_mul_of_nonneg_right (show 1 - S.m ≤ S.m by linarith only [hm])
    (S.gain_nonneg hp)
  have hr := le_of_mul_le_mul_left (S.gain_linear.trans hg) S.mp
  linarith only [he,S.bad hp,S.cost_c,hr]

end Site

end
end SPR.N9.Billing

