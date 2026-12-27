import SPR.N9.Neg66.Pole

/-!
# Two pole payments rule out a physical origin beyond the unit length
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

include S hn

theorem pole_height : C G < 2*Z G/(1-G.q) := by
  have hy := G.yo.trans (omega S hn)
  have hh : G.H*(1+G.q*G.Y) < 2*G.Y := by
    linarith only [S.harmony,mul_lt_mul_of_pos_right G.ql (mul_pos G.yp G.hp)]
  have hd := sub_pos.mpr G.q1
  have hv := sub_pos.mpr G.y1
  have hp := sub_pos.mpr G.h1
  rw [C,Z,r,r]
  field_simp
  linarith only [hh,mul_lt_mul_of_pos_left hy G.hp]

theorem excess : C G-2*W G < 2*J G^2 := by
  have hh : 2*Z G/(1-G.q) = 2*Z G*(1+J G) := by
    have hp := sub_pos.mpr G.q1
    unfold J r
    field_simp
    ring
  linarith only [hh,pole_height S hn,zw G,
    mul_lt_mul_of_pos_right (z_low S (branch S hn)) (jp G)]

theorem due (hv : 1 ≤ G.V) : 2*J G < 3*dt G := by
  have h : 2*G.q*(1-G.q) < 3*G.i := by
    have hh : G.a*(1+G.q^3*(-1)) < G.a := by
      linarith only [mul_pos G.ap (pow_pos G.qp 3)]
    have ha : 1-G.q < G.a := by
      linarith only [mul_lt_mul_of_pos_left (fee S hn hv) (sub_pos.mpr G.q1),hh]
    linarith only [i_low S hn hv,mul_lt_mul_of_pos_right ha G.qp]
  have hp : 2*J G < 3*(G.i/(1-G.q)^2) := by
    have hq := sub_pos.mpr G.q1
    rw [J,r]
    field_simp
    linarith only [h]
  linarith only [hp,dt_i (t1 S)]

theorem smallV : G.V < 1 := by
  by_contra! hv
  have hh : J G < 5/7 := by
    rw [J,r,div_lt_iff₀ (sub_pos.mpr G.q1)]
    linarith only [pole S hn hv]
  have ht : 1/2 ≤ time G := by
    rw [time,le_div_iff₀ (add_pos one_pos G.vp)]
    linarith only [hv]
  have hg := gamma_low S
  unfold threshold at hg
  linarith only [hg,hn,excess S hn,due S hn hv,hh,ht,pow_le_pow_left₀ (jp G).le hh.le 2]

end
end SPR.N9.Neg66
