import SPR.N9.Finish66.Transport

/-!
# The two lower bounds used in every sign case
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

theorem initial : Good G (point G).a₀ (point G).b₀ := by
  have h := Short66.below S.toCoeffs
  unfold Short66.targetY Short66.root at h
  rw [div_mul_eq_mul_div,div_lt_iff₀ (zp G)] at h
  rw [Box.a₀,Box.b₀,Y,V]
  norm_num [point,N]
  have := Short66.zp (G := G)
  have := G.yp
  exact transport S (by positivity) (by linarith only [h])

theorem next : Good G (point G).a₁ (point G).b₁ := by
  rw [Box.a₁,Box.b₁,X,P]
  norm_num [point,N]
  have := Low66.dp G
  have := sub_pos.mpr (G.xy.trans G.y1)
  exact transport S (by positivity) (by linarith only [Power66.limit_delta S])

theorem gate : (point G).gate ≤ 0 := by
  have ht := Power66.rate_pos S
  change 0 < 2+C G-13*time G/5-L₀ G at ht
  have hu := Power66.cover S (sub_nonneg.mpr G.iq.le)
  rw [zero_div] at hu
  have hh : G.ℓ/Power66.U G.ℓ < 2+C G := by
    linarith only [ht,hu,time_pos G,G.ip]
  rw [div_lt_iff₀ (Power66.up G),C,r] at hh
  rw [Box.gate,W_eq]
  norm_num [point,N]
  have := sub_pos.mpr G.h1
  field_simp at hh
  linarith only [hh]

end
end SPR.N9.Finish66
