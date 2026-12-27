import SPR.N9.Low66.Gap

/-!
# Both sign cases use the same threshold before the last pole is substituted
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

include S

theorem branch (hn : gamma G S.a₀ ≤ 0) : testSign G := by
  unfold testSign
  linarith only [hn,gamma_low S,zw G]

theorem negative (hn : gamma G S.a₀ ≤ 0) :
    -gamma G S.a₀ < J G-W G-time G/2 := by
  have h := gamma_low S
  unfold threshold at h
  linarith only [height_cap S (branch S hn),h,zw G]

theorem w_low (hn : gamma G S.a₀ ≤ 0) : W G < J G-time G/2 := by
  linarith only [negative S hn,hn]

theorem omega (hn : gamma G S.a₀ ≤ 0) : G.ω < G.q := by
  have h : r G.ω < r G.q := by
    change W G < J G
    linarith only [w_low S hn,time_pos G]
  rw [r,r,div_lt_div_iff₀ (sub_pos.mpr G.op) (sub_pos.mpr G.q1)] at h
  linarith only [h]

end
end SPR.N9.Low66
