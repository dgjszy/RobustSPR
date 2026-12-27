import SPR.N9.Summit.Panel
import SPR.N9.Summit.Late
import SPR.N9.Summit.Transfer

/-!
# All charges use precisely the same last root
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem smooth_tip :
    L.leftV * (1 + L.beta) * (1 - L.H₀) * (1 - L.B₀) <
    L.rightV * (1 + L.offset) * (1 - L.D₀) * (1 - L.tip) :=
  Summit.last_transfer L.leftV_pos L.rightV_pos L.yv L.V1 L.tip_pos L.B1' L.H1'
    L.DV L.offset_pos L.beta_gt L.actual_factor L.at_v

theorem tip_second :
    let P := L.tipPanel
    (P.b - L.atTip.Y L.σ) * (P.b - P.X) * (P.b + P.β) * (P.b - P.H) ^ 2 <
      (P.b + P.δ) * (P.b - P.C) * (P.b - P.D) * P.b * (P.b - P.B) := by
  have hw := L.atTip.wp
  simp only [tipPanel,L.atTip.diff,L.atTip.sum]
  rw [RatioCost.Shift.Y]
  field_simp
  exact L.second_W

theorem tip_third :
    let P := L.tipPanel
    (P.U - L.atTip.Y L.σ) * (P.U + P.β) * (P.U - P.H) ^ 2 * (P.E - P.U) * P.Q <
      (P.U + P.δ) * (P.C - P.U) * (P.U - P.D) * P.U * (P.U - 1) := by
  have hw := L.atTip.wp
  have hp := mul_pos (mul_pos (mul_pos
    (sub_pos.mpr (L.sigma_x.trans L.XU)) (add_pos L.yu (L.offset_pos.trans L.beta_gt)))
    (pow_pos (sub_pos.mpr L.hpU) 2)) (sub_pos.mpr L.UE)
  have ht := (mul_lt_mul_of_pos_left (L.cost_tip) hp).trans L.third_W
  dsimp only
  change (L.atTip.Y L.U - L.atTip.Y L.σ) * (L.atTip.Y L.U + L.atTip.N L.beta) *
      (L.atTip.Y L.U - L.atTip.Y L.H₀) ^ 2 * (L.atTip.Y L.E₀ - L.atTip.Y L.U) *
      (L.tipPanel).Q <
    (L.atTip.Y L.U + L.atTip.N L.offset) * (L.atTip.Y L.C₀ - L.atTip.Y L.U) *
      (L.atTip.Y L.U - L.atTip.Y L.D₀) * L.atTip.Y L.U * (L.atTip.Y L.U - 1)
  rw [L.atTip.diff,L.atTip.sum,L.atTip.diff,L.atTip.diff,L.atTip.sum,L.atTip.diff,
    L.atTip.diff,L.atTip.above,RatioCost.Shift.Y]
  field_simp
  exact ht

theorem tip_fourth :
    let P := L.tipPanel
    (L.atTip.Y L.σ - P.V) * P.charge * P.Q * (1 + P.β) * (1 - P.H) * (1 - P.B) <
      (P.C - P.V) * (P.X - P.V) * (1 + P.δ) * (1 - P.D) := by
  have hw := L.atTip.wp
  have hp := mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr L.sV) L.cost_reduction.1)
    (add_pos one_pos (L.offset_pos.trans L.beta_gt))) (sub_pos.mpr L.H1')) (sub_pos.mpr L.B1')
  have ht := mul_lt_mul_of_pos_left (L.cost_tip) hp
  have ha := L.smooth_tip
  unfold leftV rightV at ha
  dsimp only
  rw [L.fourth_tip]
  simp only [tipPanel,L.atTip.diff,L.atTip.add,L.atTip.below]
  field_simp
  change (L.σ - L.V) * L.feeV * (L.tipPanel).Q * (1 + L.beta) *
    (1 - L.H₀) * (1 - L.B₀) <
    (1 - L.tip) * (L.C₀ - L.V) * (L.X₀ - L.V) * (1 + L.offset) * (1 - L.D₀)
  linarith only [ht,ha]

end
end SPR.N9.Bend.Fan
