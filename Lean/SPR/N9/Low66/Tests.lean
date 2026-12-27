import SPR.N9.Low66.Den

/-!
# Read both rectangle certificates at the physical pole
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

include S

theorem low_test (h : testSign G) (hl : 5*G.q ≤ 2) :
    (1+G.q)*(2*G.i+ceiling G*(G.i+ceiling G))+
      2*G.q*ceiling G*(G.i+ceiling G) ≤ 2*G.q := by
  have hh := small_test G.qp hl (input S h)
  dsimp only [test] at hh
  rw [scaled,ceiling_eq S h] at hh
  norm_num [Cross.Cone.N] at hh
  apply le_of_mul_le_mul_left _ (mul_pos (add_pos one_pos G.qp) (pow_pos (den_pos S h) 2))
  linarith only [hh]

theorem high_test (h : testSign G) (hl : 2 ≤ 5*G.q) :
    G.i*(3*(1+G.q)+2*(G.i+ceiling G)) ≤ 3*G.q-G.i-ceiling G := by
  have hh := big_test G.q1 hl (input S h)
  dsimp only [test] at hh
  rw [scaled,ceiling_eq S h] at hh
  norm_num [Cross.Cone.N] at hh
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos (add_pos one_pos G.qp) 2) (den_pos S h))
  linarith only [hh]

theorem ratioX : 3*G.X < 2*G.R := by
  have hl : 3*G.X ≤ 2*Short66.targetY G := by
    have hx := Short66.zp (G := G)
    have hu := Short66.zu (G := G)
    have hy := G.yp
    unfold Short66.targetY Short66.root
    rw [← Short66.zY (G := G)]
    field_simp
    linarith only [hu,pow_le_one₀ hx.le hu (n := 2)]
  linarith only [hl,Short66.below S.toCoeffs]

end
end SPR.N9.Low66
