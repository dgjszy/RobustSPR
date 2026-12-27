import SPR.N9.Low66.TablesReal

/-!
# The rational ceiling is evaluated with the same early pole
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

open Set
def coord (G : Gaps) := G.i/budget G.q

theorem coord_pos (G : Gaps) : 0 < coord G :=
  div_pos G.ip (div_pos (mul_pos G.qp (sub_pos.mpr G.q1)) (add_pos one_pos G.qp))

theorem scaled (G : Gaps) : early G.q (coord G) = G.i*(1+G.q) := by
  have h := G.qp
  have hq := sub_pos.mpr G.q1
  simp only [coord,budget,early,Cross.Cone.N,Nat.cast_one]
  field_simp

include S

theorem input (h : testSign G) : coord G ∈ Icc (0:ℝ) 1 :=
  ⟨(coord_pos G).le, ((div_lt_one (G.ip.trans ((it G).trans (short S h)))).mpr
    ((it G).trans (short S h))).le⟩

theorem read_i :
    delta_i G*((1+G.q)*(1-G.q)*(1+G.q-G.q*coord G)) = num G.q (coord G) := by
  have hp := G.qp
  have hh := sub_pos.mpr G.q1
  have hi := sub_pos.mpr ((add_lt_add_right (it G) G.q).trans (t1 S))
  simp only [delta_i,J,r,num,coord,budget,Cross.Cone.N,Nat.cast_one]
  field_simp
  ring

theorem pq (h : testSign G) : 0 < 1-3*G.i+delta_i G := by
  have he : 0 < 1-3*G.i := by linarith only [it G,small S h]
  exact add_pos he ((mul_pos he (zp G)).trans (read S h))

theorem den_eq (h : testSign G) :
    den G.q (coord G) =
    (1-3*G.i+delta_i G)*((1+G.q)*(1-G.q)*(1+G.q-G.q*coord G)) := by
  rw [den,scaled,← read_i S]
  norm_num [Cross.Cone.N]
  ring

theorem den_pos (h : testSign G) : 0 < den G.q (coord G) := by
  have hk : 0 < 1+G.q-G.q*coord G := by
    linarith only [mul_le_of_le_one_right G.qp.le (input S h).2]
  rw [den_eq S h]
  exact mul_pos (pq S h) (mul_pos (mul_pos (add_pos one_pos G.qp) (sub_pos.mpr G.q1)) hk)

theorem ceiling_eq (h : testSign G) :
    num G.q (coord G) = ceiling G * den G.q (coord G) := by
  rw [den_eq S h,←read_i S,ceiling,← mul_assoc (_/_),div_mul_cancel₀ _ (pq S h).ne']

end
end SPR.N9.Low66
