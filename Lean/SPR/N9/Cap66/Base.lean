import SPR.N9.Cap66.Cases

/-!
# A lower cutoff on R using the same two affine tests
-/
namespace SPR.N9.Cap66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
variable {G : Gaps} (S : Model G)

theorem speed : (k G-charge G)*G.R < 4*G.R/3 := by
  unfold k
  linarith only [mul_pos G.lp G.Rp,mul_nonneg (charge_nn (G := G)) G.Rp.le]

include S

theorem small (hr : G.R ≤ 7/20) : G.δ < 7/46 := by
  have hx : 23/30 ≤ 1-G.X := by linarith only [ratioX S,hr]
  have hp := charge_nn (G := G)
  have ht := sub_pos.mpr (more.trans G.l1 : charge G < 1)
  linarith only [Power66.limit_delta S,mul_le_mul_of_nonneg_right hx (Low66.dp G).le,
    mul_nonneg (mul_pos G.Rp G.lp).le ht.le,mul_nonneg G.Rp.le hp,hr]

theorem bounded (hr : G.R ≤ 7/20) : C G*(1-G.Y) ≤ 23/50 := by
  have hh : G.H ≤ 161/390 := by
    linarith only [delta_Y G,mul_lt_mul_of_pos_left (small S hr) G.hp,
      yR S.toCoeffs,hr]
  have hc : C G ≤ 161/229 := by
    rw [C,r,div_le_iff₀ (sub_pos.mpr G.h1)]
    linarith only [hh]
  have he : C G*(1-G.Y)=G.Y+C G*G.δ := by
    rw [C,r]
    have h := sub_pos.mpr G.h1
    field_simp
    linarith only [delta_Y G]
  rw [he]
  linarith only [yR S.toCoeffs,hr,mul_le_mul hc (small S hr).le
    (Low66.dp G).le (by norm_num)]

theorem lower : 7/20 < G.R := by
  by_contra! hr
  have h₁ := pow_le_pow_left₀ G.Rp.le hr 2
  have h₂ : 1-G.X*G.Y-23/50 > (k G-charge G)*G.R := by
    linarith only [Neg66.xy S,h₁,speed (G := G),hr]
  rcases le_or_gt (rate G) 0 with h|h
  · have hh := easy S h
    unfold n₀ at hh
    linarith only [hh,h₂,Power66.ell S,mul_pos (sub_pos.mpr (more (G := G))) G.yp,
      charge_nn (G := G)]
  have hh := pos_bound S h
  unfold n₁ cut at hh
  linarith only [hh,h₂,bounded S hr,
    mul_nonneg (sub_nonneg.mpr G.y1.le) (add_nonneg (div_nonneg G.lp.le (Power66.up G).le)
      (div_nonneg (charge_nn (G := G)) (Power66.two G).le))]

end
end SPR.N9.Cap66
