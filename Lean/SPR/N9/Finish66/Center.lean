import SPR.N9.Finish66.Price

/-!
# The middle comparison gives strict negativity at R
-/
namespace SPR.N9.Finish66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
open Short66 (z zY)
open Cap66 (k n₀ n₁ rate cut kp)
open Cross.Cone (N)
variable {G : Gaps} (S : Model G)

include S

theorem bonus_bound : Middle66.reserve G ≤ bonus G := by
  have h₃ := Short66.early_bound S.toCoeffs
  rw [←delta_Y G] at h₃
  have hm : G.e/G.H ≤ z G*(1-G.δ)/(1+z G) := by
    rw [div_le_iff₀ G.hp,div_mul_eq_mul_div]
    exact h₃.le.trans_eq (by ring)
  have := den S
  have := sub_pos.mpr G.h1
  have := Low66.dp G
  have := div_pos G.ep G.hp
  unfold Middle66.reserve bonus
  gcongr

theorem spent : Cap66.amount G ≤ (G.ℓ-charge G)^2/4+
    (k G*G.R)*charge G*(G.ℓ-charge G+k G*G.R*G.ℓ) := by
  have hb : G.B ≤ k G*G.R*charge G :=
    (scale (G := G)).symm.le.trans (mul_le_mul_of_nonneg_right (Cap66.coefficient S).le charge_nn)
  have h := Cap66.coefficient S
  have := G.lp
  have := G.ap
  have := sub_pos.mpr (Cap66.more (G := G))
  have := G.Bp.trans hb
  unfold Cap66.amount
  gcongr

theorem center : leading G*G.R^2 < linear G*G.R+constantTerm G := by
  have h := Cap66.joint S
  unfold Cap66.pair at h
  unfold leading linear constantTerm
  linarith only [S.middle,h,spent S,bonus_bound S,
    mul_le_mul_of_nonneg_left (increment_bound S) G.Rp.le]

end
end SPR.N9.Finish66
