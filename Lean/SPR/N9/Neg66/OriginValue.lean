import SPR.N9.Neg66.Factor

/-!
# Keep the actual amplitude at zero in both sign branches
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

include S

theorem zero :
    (G.V-G.A)*(G.V+G.X)*(G.V+G.Y)*(1+G.V*G.i) ≤
      (G.V-G.d)*G.V*(G.R+G.a*G.V)*(1+G.V*G.q) := by
  have hx : 0 ≤ G.width (-G.V) := by
    rw [S.expansion]
    simpa using S.h₀
  have hh := mul_le_mul_of_nonneg_right (sub_le_sub_left G.bA.le G.V)
    (mul_pos (mul_pos (add_pos G.vp G.xp) (add_pos G.vp G.yp))
      (add_pos one_pos (mul_pos G.vp G.ip))).le
  unfold Gaps.width at hx
  unfold Gaps.R
  linarith only [hx,hh]

theorem low_bound :
    G.low*(1+G.V*G.i) ≤ (G.R+G.a*G.V)*(1+G.V*G.q)*(1+G.V*G.w) := by
  have hd := sub_pos.mpr G.dv
  rw [low,div_mul_eq_mul_div,div_le_iff₀ G.vp]
  simp only [div_mul_eq_mul_div]
  rw [div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right (zero S)
    (add_pos one_pos (mul_pos G.vp G.wp)).le]

theorem raw :
    G.low*G.ratio ≤ G.a*(G.V+G.ω)*(1+G.V)*(1+G.V*G.w) := by
  have hh : 1+G.V*G.q ≤ (1+G.V*G.i)*(1+G.V) := by
    linarith only [mul_lt_of_lt_one_right G.vp G.q1,mul_pos (mul_pos G.vp G.ip)
      (add_pos one_pos G.vp)]
  apply le_trans (mul_le_of_le_one_right G.lp₀.le G.ratio_lt.le)
  apply le_of_mul_le_mul_right _ (add_pos one_pos (mul_pos G.vp G.ip))
  have he := low_bound S
  unfold Gaps.R at he
  linarith only [he,mul_le_mul_of_nonneg_left hh (mul_pos
    (mul_pos G.ap (add_pos G.vp G.op₀)) (add_pos one_pos (mul_pos G.vp G.wp))).le]

theorem origin_scaled :
    factor G*(G.M/(G.V+G.M)/(G.V+1)*G.low*G.ratio) ≤ G.R*(1+G.V*G.w) := by
  have h : factor G*G.M*(G.V+G.ω) ≤ G.ω*(G.V+G.M) := by
    linarith only [mul_le_mul_of_nonneg_right (fm G) G.vp.le,
      mul_le_mul_of_nonneg_right (fu G) (mul_pos G.mp₀ G.op₀).le]
  have hv := G.vp
  have hp := G.mp₀
  have ht := fp G
  have hh := mul_le_mul_of_nonneg_left (raw S) (mul_pos ht hp).le
  rw [Gaps.R]
  field_simp
  linarith only [hh,mul_le_mul_of_nonneg_right h
    (mul_pos (mul_pos G.ap (add_pos one_pos hv)) (add_pos one_pos (mul_pos hv G.wp))).le]

theorem constant_scaled :
    G.a*factor G^2*G.constant ≤ G.R^2*(G.a*G.V*S.c*(1+G.V*G.w)^2) := by
  have ht := fp G
  have hm := G.mp₀
  have hv := G.vp
  have hl := G.lp₀
  have hr := G.ratio_pos
  have he := pow_le_pow_left₀ (by positivity) (origin_scaled S) 2
  unfold constant
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos G.ap G.sp).le,
    mul_lt_mul_of_pos_left (Short66.below_c S.toSource) (mul_pos
      (mul_pos G.ap (pow_pos G.Rp 2)) (pow_pos (add_pos one_pos (mul_pos hv G.wp)) 2))]

end
end SPR.N9.Neg66
