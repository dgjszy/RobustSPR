import SPR.N9.RatioCost.Normalize

/-!
# The three estimates (1642) hold simultaneously on one normalized panel
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

variable (hs : 1 < L.σ)
theorem panel_third :
    let P := L.panel hs
    (P.U - P.σ) * (P.U + P.β) * (P.U - P.H) ^ 2 * (P.E - P.U) * P.Q <
      (P.U + P.δ) * (P.C - P.U) * (P.U - P.D) * P.U * (P.U - 1) := by
  have hw := L.trans.wp
  have hp := mul_pos (mul_pos (mul_pos
    (sub_pos.mpr (L.sigma_x.trans L.XU)) (add_pos L.yu (L.offset_pos.trans L.beta_gt)))
    (pow_pos (sub_pos.mpr L.hpU) 2)) (sub_pos.mpr L.UE)
  have ht := (mul_lt_mul_of_pos_left (L.panel_rate hs) hp).trans L.third_same
  dsimp only
  change (L.trans.Y L.U - L.trans.Y L.σ) * (L.trans.Y L.U + L.trans.N L.beta) *
      (L.trans.Y L.U - L.trans.Y L.H₀) ^ 2 * (L.trans.Y L.E₀ - L.trans.Y L.U) *
      (L.panel hs).Q <
    (L.trans.Y L.U + L.trans.N L.offset) * (L.trans.Y L.C₀ - L.trans.Y L.U) *
      (L.trans.Y L.U - L.trans.Y L.D₀) * L.trans.Y L.U * (L.trans.Y L.U - 1)
  rw [L.trans.diff,L.trans.sum,L.trans.diff,L.trans.diff,L.trans.sum,L.trans.diff,
    L.trans.diff,L.trans.above,RatioCost.Shift.Y]
  field_simp
  exact ht

theorem panel_fourth :
    let P := L.panel hs
    (P.σ - P.V) * P.charge * P.Q * (1 + P.β) * (1 - P.H) * (1 - P.B) <
      (P.C - P.V) * (P.X - P.V) * (1 + P.δ) * (1 - P.D) := by
  have hw := L.trans.wp
  have hp := mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr L.sV) L.cost_reduction.1)
    (add_pos one_pos (L.offset_pos.trans L.beta_gt))) (sub_pos.mpr L.H1')) (sub_pos.mpr L.B1')
  have ht := mul_lt_mul_of_pos_left (L.panel_rate hs) hp
  have ha := L.smooth
  unfold leftV rightV at ha
  dsimp only
  rw [L.panel_fee]
  simp only [panel,L.trans.diff,L.trans.add,L.trans.below]
  field_simp
  change (L.σ - L.V) * L.feeV * (L.panel hs).Q * (1 + L.beta) *
    (1 - L.H₀) * (1 - L.B₀) <
    (1 - L.Z₀) * (L.C₀ - L.V) * (L.X₀ - L.V) * (1 + L.offset) * (1 - L.D₀)
  have hb := mul_pos (mul_pos (mul_pos L.rightV_pos (add_pos one_pos L.offset_pos))
    (sub_pos.mpr L.cut.D1)) (mul_pos L.Zp hw)
  change 0 < L.rightV * (1 + L.offset) * (1 - L.D₀) * (L.Z₀ * (1 - L.Z₀)) at hb
  unfold rightV at hb
  linarith only [ht,ha,hb]

theorem paid (h : L.prices) : (L.panel hs).Paid :=
  ⟨L.trans.inv (L.cut.ZH.trans (L.cut.HG.trans L.cut.GB)) L.B1' L.cut.X1
    (L.XU.trans L.UE) L.inverse_cost,L.panel_first hs h,L.panel_second hs,
    L.panel_third hs,L.panel_fourth hs⟩

/-- The simultaneous shifted constraints on this very realization. -/
theorem necessary {R : ℝ[X]} (h : Peel L.P R L.a L.b L.w) (hn : ¬ L.exceeds R) :
    (L.panel (L.sigma_gt h hn)).Paid :=
  L.paid _ (L.compare_prices (L.rising h (le_of_not_gt ((L.strict_test h).not.mpr hn))).2.1)

end
end SPR.N9.Bend.Fan
