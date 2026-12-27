import SPR.N9.Billing.Edge
import SPR.N9.Billing.Envelope

/-!
# A common loss bound for all three high pairs
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def f := S.V - S.r
def penalty := S.T * (2 * S.x + S.m) * S.V / 4

theorem gammaT : S.γ S.f = S.z * (S.δ + S.B * S.T) := by
  rw [γ,f,mul_add S.z,mul_left_comm S.z S.B,T,mul_div_cancel₀ _ S.zp.ne',z]
  ring

theorem penalty_n : 0 ≤ S.penalty :=
  div_nonneg (mul_nonneg (mul_nonneg S.Tn
    (add_pos (mul_pos (by norm_num) S.xp) S.mp).le) S.Vp.le) (by norm_num)

theorem cost_nonneg {y : ℝ} (hn : 0 ≤ y) (hy : y ≤ S.V) : 0 ≤ S.cost S.f y := by
  have h₀ := S.chord S.smallV hn hy
  have he : S.cost S.f 0 = 0 := by simp [cost,hat]
  rw [← f,he,sub_zero,sub_zero,sub_zero,sub_zero,S.cost_V S.gammaT] at h₀
  have ht : 0 ≤ 1 - S.T := sub_nonneg.mpr (S.T_cost.trans (S.c_bound.trans (by norm_num)))
  exact nonneg_of_mul_nonneg_right ((mul_nonneg hn (mul_nonneg S.Vp.le ht)).trans h₀) S.Vp

theorem edge_floor {y : ℝ} (hy : y ≤ S.V) :
    -S.penalty ≤ S.cost S.f S.V - S.cost S.f y := by
  have hn : 0 ≤ S.angle y := div_nonneg (sub_nonneg.mpr hy)
    (good S.Bp.le S.B1 (hy.trans S.V1.le)).le
  have h₁ : S.T ≤ S.z * (2 * S.x + S.m) * S.V := by
    have h₂ := mul_le_of_le_one_left S.mp.le S.B1.le
    have h₃ := mul_le_of_le_one_right (mul_nonneg S.Bp.le S.mp.le) S.V1.le
    apply S.T_bound.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul S.δz.le
      (add_le_add_right (h₃.trans h₂) _) (by
        have := S.xp
        have := S.Bp
        have := S.mp
        have := S.Vp
        positivity) S.zp.le) S.Vp.le
  apply le_trans _ (S.cost_lower S.gammaT hy)
  rw [penalty]
  apply le_of_mul_le_mul_left _ S.zp
  linarith only [sq_nonneg (2 * S.z * S.angle y - S.T),mul_le_mul_of_nonneg_left h₁ S.Tn,
    mul_nonneg (mul_pos S.zp (sub_pos.mpr S.V1)).le hn]

theorem paired {y z : ℝ} (hy : y ≤ z) (hz : z ≤ S.V) :
    -S.penalty ≤ S.cost S.f z - S.cost S.f y := by
  rcases (hy.trans hz).eq_or_lt with he|he
  · have h₀ := le_antisymm hy (hz.trans he.ge)
    rw [h₀,sub_self]
    exact neg_nonpos.mpr S.penalty_n
  have h₁ := S.chord S.smallV hy hz
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  exact le_trans (mul_le_mul_of_nonpos_right (sub_le_sub_right
    hz y) (neg_nonpos.mpr S.penalty_n)) ((mul_le_mul_of_nonneg_left
      (S.edge_floor he.le) (sub_nonneg.mpr hy)).trans h₁)

end Site

end
end SPR.N9.Billing

