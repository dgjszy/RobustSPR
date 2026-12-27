import SPR.N9.Billing.Pair

/-!
# Replacing the pair while retaining the original second value
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def low := S.m / (1 + S.B * S.p)
def hatP := S.p / (1 + S.B * S.p)
def hatY := 2 * hat S.B S.y
def adjusted := (S.low * S.hatP - S.high S.B * S.hatY) / S.total S.B
def bound := S.m * S.hatP - (1 - S.m) * S.hatY

theorem initial : S.m * S.p - (1 - S.m) * (2 * S.y) ≤ S.g 0 := by
  have he : S.total 0 = 1 := by
    simp only [total,high,zero_mul,add_zero,sub_zero,one_mul,div_one,S.unit]
    ring
  rw [g,he,rate]
  simp only [hat,zero_mul,add_zero,sub_zero,one_mul,div_one]
  exact sub_le_sub_left S.cheap _

theorem adjust : S.g S.B ≤ S.adjusted := by
  rw [g,adjusted]
  exact div_le_div_of_nonneg_right (sub_le_sub_left S.dear _) (S.total_pos S.Bp.le S.B1).le

theorem lowp : 0 < S.low := div_pos S.mp S.upos
theorem low_le : S.low ≤ S.m :=
  div_le_self S.mp.le (le_add_of_nonneg_right (mul_pos S.Bp S.pp).le)
theorem high_le : 1 - S.m ≤ S.high S.B := by
  rw [← S.qeq]
  exact mul_le_of_le_one_left (S.analytic_pos S.Bp.le S.B1).le
    (pow_le_one₀ S.qp.le S.q_le)

theorem mixed : S.adjusted ≤ S.bound := by
  have hp := div_pos S.pp S.upos
  have hy : 0 ≤ S.hatY := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (div_nonneg S.yn (good S.Bp.le S.B1 (S.yV.trans S.V1).le).le)
  have he : S.low * (1 - S.m) ≤ S.m * S.high S.B :=
    mul_le_mul S.low_le S.high_le (sub_nonneg.mpr S.m1.le) S.mp.le
  rw [adjusted,bound,div_le_iff₀ (S.total_pos S.Bp.le S.B1)]
  change _ ≤ _ * (S.low + S.high S.B)
  have h₀ : 0 ≤ S.hatP + S.hatY := add_nonneg hp.le hy
  linarith only [mul_le_mul_of_nonneg_right he h₀]

end Site

end
end SPR.N9.Billing

