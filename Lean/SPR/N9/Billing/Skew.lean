import SPR.N9.Billing.Chord
import SPR.N9.Billing.Large

/-!
# The large-p case reduces to a univariate inequality
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def k := 2 + S.m + (3 - 2 * S.m) * (2 * S.x + S.m) / 4
def debit := 4 * S.δ * max 0 (S.r - S.V)
def gain := S.m * (S.p - S.V) - S.n * S.debit

theorem cut :
    S.f + S.ce S.f + S.m * S.cp S.f S.t + (1 + S.m) * S.V * (1 - S.T) -
      (3 - 2 * S.m) * S.penalty ≤ S.core S.f S.t := by
  have h₁ := S.cost_nonneg S.Zp.le S.ZV.le
  have h₂ := S.cost_nonneg S.Np.le S.NV.le
  have h₃ := S.cost_nonneg S.Rp.le S.RV.le
  have h₄ := S.paired S.LJ.le S.JV.le
  have hp := sub_pos.mpr S.m1
  have h₅ := mul_le_mul_of_nonneg_left (S.paired S.yK S.KV.le) hp.le
  have h₆ := mul_le_mul_of_nonneg_left (S.edge_floor S.yV.le) hp.le
  have h₇ := mul_nonneg S.mp.le (S.cost_nonneg S.Kp.le S.KV.le)
  rw [core,highSide,mul_assoc (1 + S.m),← S.cost_V S.gammaT]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem bad (hp : S.V ≤ S.p) :
    7 / 4 * S.V - S.r - (S.k - 1) * S.T * S.V + S.gain < 0 := by
  have ht : S.core S.f S.t < S.m * S.V + max 0 (S.e - S.n) :=
    (S.joint_neg S.small S.smallV).trans_le (S.charge_large hp)
  have he := S.cut.trans_lt ht
  have hl := mul_le_mul_of_nonneg_left (S.pay_large hp) S.mp.le
  have hf := S.even_cost S.r
  rw [← f] at hl hf
  rw [k,gain,debit]
  rw [penalty] at he
  have h₀ : S.f = S.V - S.r := rfl
  linarith only [he,hf,hl,h₀]

theorem k_limits : 1 < S.k ∧ S.k ≤ 15 / 4 := by
  constructor
  · have h₁ : 0 < 3 - 2 * S.m := by linarith only [S.m1]
    rw [k]
    linarith only [S.mp,mul_pos h₁ (add_pos (mul_pos (by norm_num : (0 : ℝ) < 2) S.xp) S.mp)]
  rw [k,← S.xm]
  linarith only [mul_nonneg (sq_nonneg (1 - S.x))
    (show 0 ≤ 2 * S.x ^ 2 + 8 * S.x + 7 by have := S.xp; positivity)]

end Site

end
end SPR.N9.Billing

