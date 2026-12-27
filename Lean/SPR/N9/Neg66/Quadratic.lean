import SPR.N9.Neg66.Difference

/-!
# The arithmetic mean of the two earlier distances controls their product
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

include S

omit hn in
theorem bandwidth : 4*G.e < G.X+G.Y := by
  apply lt_of_mul_lt_mul_right _ (add_pos G.xp G.yp).le
  linarith only [Gaps.early S.toCoeffs,mul_pos G.ep G.dp,sq_nonneg (G.X-G.Y)]

omit hn in
theorem linear : 3*(G.X+G.Y) < 4*G.R ∧ 3*G.e < G.R := by
  constructor <;> linarith only [bandwidth S,Gaps.floor S.toCoeffs]

omit hn in
theorem xy : 9*G.X*G.Y < 4*G.R^2 := by
  have h := (linear S).1
  linarith only [sq_nonneg (G.X-G.Y),pow_lt_pow_left₀ h
    (mul_nonneg (by norm_num) (add_pos G.xp G.yp).le) (by decide : (2:ℕ) ≠ 0)]

def side (G : Gaps) := J G-W G+time G
def base (G : Gaps) := J G-W G-G.i/(2*(1-G.q)^2)-2*time G

include hn

theorem cheaper : -gamma G S.a₀ < base G := by
  have h := gamma_low S
  unfold threshold at h
  unfold base
  rw [show G.i/(2*(1-G.q)^2) = G.i/(1-G.q)^2/2 by rw [div_div,mul_comm]]
  linarith only [h,residual S hn,zw G,dt_i (t1 S)]

theorem base_pos : 0 < base G := lt_of_le_of_lt (neg_nonneg.mpr hn) (cheaper S hn)

theorem side_pos : 0 < side G := by
  unfold side
  linarith only [w_low S hn,time_pos G]

theorem side_low : side G < L₀ G+8*time G/5-C G := by
  have hs : S.a₀ < L₀ G := S.right
  unfold side
  linarith only [residual S hn,zw G,delta_bound S,hs,dt_pos G (t1 S)]

end
end SPR.N9.Neg66
