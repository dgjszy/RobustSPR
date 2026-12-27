import SPR.N9.RatioCost.Price

/-!
# Put the first three estimates in equal degree for the affine transport
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem cB' : L.C₀ < L.b₀ := L.descending L.ab L.bc
theorem bE' : L.b₀ < L.E₀ := L.descending L.aη L.ηb
theorem ZU : L.Z₀ < L.U := L.descending L.au L.uZ
theorem Zb : L.Z₀ < L.b₀ := L.descending L.ab L.bZ

theorem second_same :
    (L.b₀ - L.σ) * (L.b₀ - L.X₀) * (L.b₀ + L.beta) * (L.b₀ - L.H₀) ^ 2 <
    (L.b₀ + L.offset) * (L.b₀ - L.C₀) * (L.b₀ - L.D₀) * (L.b₀ - L.Z₀) * (L.b₀ - L.B₀) := by
  have h := sub_pos.mpr L.Zb
  have he := sub_pos.mpr L.bE'
  have h₁ := mul_pos (sub_pos.mpr (L.sigma_x.trans L.Xb)) (sub_pos.mpr L.Xb)
  have h₂ := add_pos L.yb (L.offset_pos.trans L.beta_gt)
  have h₃ := pow_pos (sub_pos.mpr L.hb) 2
  have ht := mul_lt_mul_of_pos_left (mul_lt_mul (sub_lt_self _ L.Zp)
    (sub_lt_sub_right L.EJ L.b₀).le he L.yb.le) (mul_pos (mul_pos h₁ h₂) h₃)
  apply lt_of_mul_lt_mul_right _ (mul_pos h he).le
  linarith only [ht,L.movedB]

theorem third_same :
    (L.U - L.σ) * (L.U + L.beta) * (L.U - L.H₀) ^ 2 * (L.E₀ - L.U) * L.tariff <
    (L.U + L.offset) * (L.C₀ - L.U) * (L.U - L.D₀) * (L.U - L.Z₀) * (L.U - 1) := by
  have hm := mul_pos (sub_pos.mpr (L.sigma_x.trans L.XU))
    (add_pos L.yu (L.offset_pos.trans L.beta_gt))
  have hz := sub_pos.mpr L.ZU
  have he := sub_pos.mpr L.UE
  have hp := pow_pos (sub_pos.mpr L.hpU) 2
  have ht := mul_lt_mul_of_pos_left
    (mul_lt_mul (mul_lt_mul (sub_lt_self L.U L.Zp) (sub_lt_sub_right L.EJ L.U).le he L.yu.le)
      L.tariff_lt.le (mul_pos L.pos_tariff L.H₁p) (mul_pos L.yu (he.trans
        (sub_lt_sub_right L.EJ L.U))).le)
    (mul_pos hm hp)
  have h := L.movedU
  unfold offerU at h
  apply lt_of_mul_lt_mul_right _ (mul_pos hz L.H₁p).le
  linarith only [h,ht]

end
end SPR.N9.Bend.Fan
