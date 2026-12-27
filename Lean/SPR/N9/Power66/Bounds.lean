import SPR.N9.Power66.Distance

/-!
# Three strict consequences of positive late rate
-/
namespace SPR.N9.Power66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Set Low66 Cross.Cone
variable {G : Gaps} (S : Model G)

open Short66 (charge charge_bound charge_nn scale)
include S

theorem ell : G.ℓ < 21/25 := by
  have h := rate_pos S
  change 0 < 2+C G-13*time G/5-L₀ G at h
  have hu := cover S (sub_nonneg.mpr G.iq.le)
  rw [zero_div] at hu
  have hm : G.ℓ/U G.ℓ < 9/2 := by
    linarith only [h,hu,height S,time_pos G,G.ip]
  rw [div_lt_iff₀ (up G),U] at hm
  by_contra! hn
  linarith only [hn,hm,mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr G.l1.le)]

theorem discounted : G.R*(1+charge G) < 1 := by
  linarith only [gain S.toCoeffs,Ra (G := G),
    mul_nonneg (mul_pos (by norm_num : (0:ℝ)<3) G.vp).le G.Bp,
    mul_le_mul_of_nonneg_left (charge_bound S.toSource) G.Rp.le]

theorem advance : 3*G.a < (4-G.ℓ)*G.R := by
  unfold Gaps.R
  linarith only [mul_lt_mul_of_pos_left (position S) G.ap]

theorem limit_delta :
    3*(1-G.X)*G.δ < G.R*(1-G.ℓ)*(1-charge G) := by
  have h₁ : 1-G.q ≤ (1-charge G)*(1-G.i*G.H) := by
    linarith only [charge_bound S.toSource,mul_lt_of_lt_one_right G.ip G.h1,
      mul_nonneg (charge_nn (G := G)) (mul_pos G.ip G.hp).le]
  have h₂ := sub_pos.mpr ((mul_lt_of_lt_one_right G.ip G.h1).trans (G.iq.trans G.q1))
  apply lt_of_mul_lt_mul_right _ h₂.le
  linarith only [S.anchor,mul_lt_mul_of_pos_right (advance S) (sub_pos.mpr G.q1),
    mul_le_mul_of_nonneg_left h₁ (mul_pos G.Rp (sub_pos.mpr G.l1)).le]

end
end SPR.N9.Power66
