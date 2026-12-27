import SPR.N9.Summit.Costs

/-!
# Both early inequalities with the single retained root
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem move_b :
    (L.b₀ - L.σ) * (L.b₀ - L.X₀) * (L.b₀ + L.beta) * L.b₀ * (L.b₀ - L.H₀) ^ 2 *
      (L.J - L.b₀) <
    (L.b₀ + L.offset) * (L.b₀ - L.C₀) * (L.b₀ - L.D₀) * L.b₀ * (L.b₀ - L.tip) *
      (L.E₀ - L.b₀) * (L.b₀ - L.B₀) := by
  have hi := L.b_cost
  rw [bTest,L.pastB L.ra,L.upper_gap L.bs,L.upper_gap L.bh,L.lowB L.aρ L.ρb,
    L.upper_gap L.bπ,L.pastB L.ap,L.upper_gap L.bc,L.upper_gap L.bd,L.upper_gap L.bW₄,
    L.lowB L.aη L.ηb,L.upper_gap L.bB] at hi
  have h : (L.b₀ - L.σ) * (L.b₀ - L.X₀) < (L.b₀ - L.S₀) * (L.b₀ - L.P₀) :=
    L.spread.saving (L.VX.trans L.Xb)
  have h₁ := add_pos L.yb (L.offset_pos.trans L.beta_gt)
  have h₂ := pow_pos (sub_pos.mpr L.hb) 2
  have h₃ := sub_pos.mpr (L.descending L.aρ L.ρb)
  have ht := mul_lt_mul_of_pos_right h (mul_pos (mul_pos (mul_pos h₁ L.yb) h₂) h₃)
  unfold offset beta at *
  linarith only [hi,ht]

theorem move_u :
    (L.U - L.σ) * (L.U + L.beta) * L.U * (L.U - L.H₀) ^ 2 *
      (L.J - L.U) * L.H.eval L.a <
    (L.U + L.offset) * L.offer * (L.U - 1) * L.H₁.eval L.a := by
  have h : (L.U - L.σ) * (L.U - L.X₀) < (L.U - L.S₀) * (L.U - L.P₀) :=
    L.spread.saving (L.V1.trans L.U1)
  have h₁ := add_pos L.yu (L.offset_pos.trans L.beta_gt)
  have h₂ := pow_pos (sub_pos.mpr L.hpU) 2
  have h₃ := sub_pos.mpr (L.UE.trans L.EJ)
  have ht := mul_lt_mul_of_pos_right h
    (mul_pos (mul_pos (mul_pos (mul_pos h₁ L.yu) h₂) h₃) L.H₀p)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr L.XU).le
  linarith only [ht,L.u_cost]
theorem second_W :
    (L.b₀ - L.σ) * (L.b₀ - L.X₀) * (L.b₀ + L.beta) * (L.b₀ - L.H₀) ^ 2 <
    (L.b₀ + L.offset) * (L.b₀ - L.C₀) * (L.b₀ - L.D₀) * (L.b₀ - L.tip) * (L.b₀ - L.B₀) := by
  have he := sub_pos.mpr L.bE'
  have h₁ := mul_pos (sub_pos.mpr (L.sigma_x.trans L.Xb)) (sub_pos.mpr L.Xb)
  have h₂ := add_pos L.yb (L.offset_pos.trans L.beta_gt)
  have h₃ := pow_pos (sub_pos.mpr L.hb) 2
  have ht := mul_lt_mul_of_pos_left (sub_lt_sub_right L.EJ L.b₀)
    (mul_pos (mul_pos (mul_pos h₁ h₂) h₃) L.yb)
  apply lt_of_mul_lt_mul_right _ (mul_pos L.yb he).le
  linarith only [ht,L.move_b]

theorem third_W :
    (L.U - L.σ) * (L.U + L.beta) * (L.U - L.H₀) ^ 2 * (L.E₀ - L.U) * L.tariff <
    (L.U + L.offset) * (L.C₀ - L.U) * (L.U - L.D₀) * (L.U - L.tip) * (L.U - 1) := by
  have hm := mul_pos (sub_pos.mpr (L.sigma_x.trans L.XU))
    (add_pos L.yu (L.offset_pos.trans L.beta_gt))
  have hp := pow_pos (sub_pos.mpr L.hpU) 2
  have ht := mul_lt_mul_of_pos_left
    (mul_lt_mul (sub_lt_sub_right L.EJ L.U) L.tariff_lt.le
      (mul_pos L.pos_tariff L.H₁p) (sub_pos.mpr (L.UE.trans L.EJ)).le)
    (mul_pos (mul_pos hm hp) L.yu)
  have h := L.move_u
  unfold offer at h
  apply lt_of_mul_lt_mul_right _ (mul_pos L.yu L.H₁p).le
  linarith only [h,ht]

end
end SPR.N9.Bend.Fan
