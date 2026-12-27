import SPR.N8.Shared44.Slope

/-!
# Common positive multipliers for the first joint inequality
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

def W (G : Geometry) := (1-G.z*G.q)*G.U*G.t/G.u
def block (G : Geometry) := G.b*(1-G.b)*(1+G.b*G.h)*(1+G.b*G.l)
def φ (G : Geometry) := (1+G.b*G.K)*(1+G.b*G.N)/((1+G.b*G.h)*(1+G.b*G.l))
def ratioX (G : Geometry) := (1+G.b*G.x)/(1+G.x)
def shift (G : Geometry) := (1-G.b*G.Δ)/(1-G.Δ)
def ratioZ (G : Geometry) := (1+G.b*cap G.y G.j)/(1+cap G.y G.j)

variable (G : Geometry)

theorem pq_pos : 0 < 1 - G.z * G.q := by
  rw [G.lq]
  exact div_pos (mul_pos (sub_pos.mpr G.b1) G.sp) (sub_pos.mpr G.bs)

theorem Wp : 0 < W G := div_pos (mul_pos (mul_pos (pq_pos G) G.Up) G.tpos) G.up

theorem block_pos : 0 < block G :=
  mul_pos (mul_pos (mul_pos G.bp (sub_pos.mpr G.b1))
    (add_pos zero_lt_one (mul_pos G.bp G.hp))) (add_pos zero_lt_one (mul_pos G.bp G.lp))

theorem phi1 : 1 < φ G := by
  have hh := add_pos zero_lt_one (mul_pos G.bp G.hp)
  have hl := add_pos zero_lt_one (mul_pos G.bp G.lp)
  rw [φ,one_lt_div (mul_pos hh hl)]
  exact (mul_lt_mul_of_pos_right
    (add_lt_add_right (mul_lt_mul_of_pos_left (G.hy.trans G.yK) G.bp) _) hl).trans_le
    (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left G.lN G.bp.le) _)
      (add_pos zero_lt_one (mul_pos G.bp G.Kp)).le)

theorem phi_pos : 0 < φ G := zero_lt_one.trans (phi1 G)

theorem phi_block :
    φ G * block G = G.b * (1 - G.b) * (1 + G.b * G.K) * (1 + G.b * G.N) := by
  have u_0 := G.bp
  have u_1 := G.hp
  have u_2 := G.lp
  unfold φ block
  field_simp

theorem ev_node : ev G (-G.b) = -block G := by
  unfold ev block
  ring

theorem x_pos : 0 < ratioX G := div_pos (add_pos zero_lt_one (mul_pos G.bp G.xp))
  (add_pos zero_lt_one G.xp)

theorem shift_pos : 0 < shift G := div_pos
  (sub_pos.mpr ((mul_lt_of_lt_one_right G.bp G.D1).trans G.b1)) (sub_pos.mpr G.D1)

theorem z_pos : 0 < ratioZ G :=
  div_pos (add_pos zero_lt_one (mul_pos G.bp (cap_pos G.jp G.yp)))
    (add_pos zero_lt_one (cap_pos G.jp G.yp))

theorem move_eq : (1 - G.z * G.q) * (1 - G.b / G.s) = 1 - G.b := by
  rw [G.lq]
  have hs := G.sp
  have hb := sub_pos.mpr G.bs
  field_simp

end
end SPR.N8.Shared44
