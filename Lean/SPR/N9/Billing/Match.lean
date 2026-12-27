import SPR.N9.Billing.Loss
import SPR.N9.Billing.Jensen

/-!
# A common effective pair for the high terms at the second mark
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def q := Real.sqrt ((1 - S.m) / S.high S.B)
def y := (1 - S.q) / S.B

theorem qp : 0 < S.q := Real.sqrt_pos.mpr
  (div_pos (sub_pos.mpr S.m1) (S.analytic_pos S.Bp.le S.B1))

theorem qeq : S.q ^ 2 * S.high S.B = 1 - S.m := by
  have hp := S.analytic_pos S.Bp.le S.B1
  rw [q,Real.sq_sqrt (div_pos (sub_pos.mpr S.m1) hp).le,div_mul_cancel₀ _ hp.ne']

theorem q_le : S.q ≤ 1 := by
  apply le_of_sq_le_sq _ one_pos.le
  apply le_of_mul_le_mul_right _ (S.analytic_pos S.Bp.le S.B1)
  rw [S.qeq,← S.unit,one_pow,one_mul,high]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := good S.Bp.le S.B1 ((S.σV i).trans S.V1).le
  have h₂ := good S.Bp.le S.B1 ((S.τV i).trans S.V1).le
  rw [le_div_iff₀ (mul_pos h₁ h₂)]
  apply mul_le_of_le_one_right (S.weight_pos i).le
  exact mul_le_one₀ (sub_le_self _ (mul_pos S.Bp (S.σp i)).le) h₂.le
    (sub_le_self _ (mul_nonneg S.Bp.le (S.τn i)))

theorem q_ge : 1 - S.B * S.K ≤ S.q := by
  apply le_of_sq_le_sq _ S.qp.le
  apply le_of_mul_le_mul_right _ (S.analytic_pos S.Bp.le S.B1)
  rw [S.qeq,← S.unit,high,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := good S.Bp.le S.B1 ((S.σV i).trans S.V1).le
  have h₂ := good S.Bp.le S.B1 ((S.τV i).trans S.V1).le
  have h₃ := good S.Bp.le S.B1 (S.KV.trans S.V1).le
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos h₁ h₂),mul_comm _ (S.weight i),sq]
  apply mul_le_mul_of_nonneg_left _ (S.weight_pos i).le
  exact mul_le_mul (sub_le_sub_left (mul_le_mul_of_nonneg_left (S.σK i) S.Bp.le) _)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ((S.τH i).trans S.HK.le) S.Bp.le) _)
    h₃.le h₁.le

theorem yn : 0 ≤ S.y := div_nonneg (sub_nonneg.mpr S.q_le) S.Bp.le
theorem yK : S.y ≤ S.K := (div_le_iff₀ S.Bp).mpr (by linarith only [S.q_ge])
theorem yV : S.y < S.V := S.yK.trans_lt S.KV
theorem yq : 1 - S.B * S.y = S.q := by
  rw [y,mul_div_cancel₀ _ S.Bp.ne']
  ring

theorem match_high : S.high S.B = (1 - S.m) / S.q ^ 2 := by
  rw [eq_div_iff (pow_pos S.qp 2).ne',mul_comm,S.qeq]

end Site

end
end SPR.N9.Billing

