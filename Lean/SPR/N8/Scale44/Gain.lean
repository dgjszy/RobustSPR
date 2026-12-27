import SPR.N8.Scale44.Offset

/-!
# Using both the true first-contact bound and the short early chord
-/

namespace SPR.N8.Scale44

open Polynomial

noncomputable section

namespace Geometry

variable (G : Geometry)

def lower := 1-G.t*G.J+(G.b-G.z)*(1-G.t)*(1-G.J)
def top := (1-G.z*(1-G.t))*(1-G.z*(1-G.J))

theorem ul : G.u < G.l₀ :=
  add_lt_add_right (mul_lt_mul_of_pos_left G.tj (sub_pos.mpr G.b1)) _

theorem lower_ge : 1 - G.t * G.J ≤ G.lower :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr G.zb.le)
    (sub_nonneg.mpr (G.tj.trans G.J1).le)) (sub_nonneg.mpr G.J1.le))

theorem lower_pos : 0 < 1 - G.t * G.J :=
  sub_pos.mpr ((mul_lt_of_lt_one_right G.tpos G.J1).trans (G.tj.trans G.J1))

theorem L_eq : G.L * (G.u * G.l₀) = G.lower := by
  have u_0 := G.bp
  have u_1 := G.dp
  have u_2 := G.yp
  unfold L u l₀ lower a t J
  field_simp
  ring

theorem shift_eq : (1 + (G.a - G.b) * G.L) * (G.u * G.l₀) = G.top := by
  rw [add_mul,one_mul,mul_assoc,G.L_eq]
  unfold lower top u l₀ a
  ring

theorem g_balance :
    (G.L + G.q / G.b * (1 + (G.a - G.b) * G.L)) * G.l₀ ^ 2 =
    G.lower * (G.l₀ / G.u) + G.H * G.top / G.b := by
  have hu := G.up
  have hb := G.bp
  rw [← G.shift_eq,← G.L_eq,H]
  field_simp

end Geometry

namespace Early

variable {G : Geometry} (E : Early G)

include E

theorem near : G.z ≤ G.u * G.l₀ / (1 - G.t * G.J) := by
  rw [le_div_iff₀ G.lower_pos]
  have hh := mul_lt_mul_of_pos_left E.price G.zp
  have h := mul_lt_mul_of_pos_right (hh.trans G.m0z) (mul_pos G.up G.lp')
  rw [mul_assoc,G.L_eq,one_mul] at h
  exact (mul_le_mul_of_nonneg_left G.lower_ge G.zp.le).trans h.le

theorem cost : G.L + G.q / G.b * (1 + (G.a - G.b) * G.L) ≤ G.B ^ 2 / G.z := by
  have h : G.z*(G.m0+G.q/G.b*(1+(G.a-G.b)*G.m0)) < G.B :=
    sub_pos.mp (G.offset_identity.trans_gt
      (mul_pos (mul_pos G.zp G.m0p) (sub_pos.mpr G.B1)))
  rw [le_div_iff₀ G.zp,mul_comm _ G.z]
  have hs : G.B ≤ G.B^2 := by rw [pow_two]; exact le_mul_of_one_le_left G.Bp.le G.B1.le
  refine le_trans ?_ (h.le.trans hs)
  exact mul_le_mul_of_nonneg_left (add_le_add E.price.le (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left E.price.le (sub_nonneg.mpr G.ba.le)) _)
    (div_pos G.qp G.bp).le)) G.zp.le

theorem g₃ : (1 - G.i) * (G.lower + G.H * G.top / G.b) ≤ G.g * G.i := by
  have h := mul_le_mul_of_nonneg_right E.cost (sq_nonneg G.l₀)
  rw [G.g_balance] at h
  have hh := le_mul_of_one_le_right (G.lower_pos.le.trans G.lower_ge)
    ((one_le_div G.up).mpr G.ul.le)
  refine (mul_le_mul_of_nonneg_left ((add_le_add_left hh _).trans h)
    (sub_nonneg.mpr G.i1.le)).trans_eq ?_
  have hi := G.ip
  unfold Geometry.g Geometry.amp
  field_simp

end Early

end
end SPR.N8.Scale44
