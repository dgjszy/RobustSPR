import SPR.N8.Shared44.Debit

/-!
# An upper bound from the actual second node, valid on both sides of the true root
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

namespace Shape

variable {G : Geometry} (Q : Shape G)

def fee (G : Geometry) := G.i/(G.i-G.b)*(G.w/(G.b-G.w))/(1+G.b*G.j)
def rem (G : Geometry) := G.w*(G.b-G.c)/((G.b-G.w)*(1-G.c)*G.b)

theorem node_eq (G : Geometry) :
    W G * (-(od G (-G.b) * low G (-G.b))) * fee G =
    φ G * block G * rem G := by
  rw [phi_block]
  have hz := move_eq G
  have hv : G.t*(1+G.b*G.d) = G.u := by
    unfold Geometry.u Geometry.t
    have hp := G.dp
    field_simp
    ring
  have he : od G (-G.b) =
      (1-G.b/G.s)*(1+G.b*G.d)*(1+G.b*G.j)*(1-G.b/G.c) := by
    unfold od
    ring
  have hl : low G (-G.b) = (1+G.b*G.K)*(1+G.b*G.N)*(1-G.b/G.i) := by
    unfold low
    ring
  rw [he,hl,W,fee]
  have aux : G.U*(1-G.b/G.c) = -(G.b-G.c)/(1-G.c) := by
    have hh := sub_pos.mpr G.c1
    have hc := G.cp
    unfold Geometry.U
    field_simp
    ring
  have u_0 := G.up
  have u_1 := G.bp
  have u_2 := G.jp
  have u_3 := G.ip
  have hi := sub_pos.mpr G.bi
  have hw := sub_pos.mpr G.wb
  have hc := sub_pos.mpr G.c1
  have hr : (1-G.b/G.i)*G.i = G.i-G.b := by
    rw [sub_mul,one_mul,div_mul_cancel₀ _ G.ip.ne']
  calc
    _ = -((1-G.z*G.q)*(1-G.b/G.s))*(G.U*(1-G.b/G.c))*
      (G.t*(1+G.b*G.d))*((1-G.b/G.i)*G.i)*(1+G.b*G.K)*(1+G.b*G.N)*G.w /
        (G.u*(G.i-G.b)*(G.b-G.w)) := by
          field_simp
    _ = _ := by
      rw [hz,aux,hv,hr,rem]
      field_simp

theorem rem_le (G : Geometry) : rem G ≤ G.V := by
  have hb := G.bp
  have hw := sub_pos.mpr G.wb
  have hc := sub_pos.mpr G.c1
  have hv := sub_pos.mpr G.w1
  have hp := G.wp
  unfold rem Geometry.V
  field_simp
  linarith only [mul_pos (sub_pos.mpr G.wc) (sub_pos.mpr G.b1)]

variable (A : Q.Readings)

theorem touch_eq :
    (-A.F (-G.b)) * block G = -(od G (-G.b) * low G (-G.b)) := by
  have hh := A.touch
  rw [ev_node] at hh
  linarith only [hh]

theorem upper_fee : W G * A.F 0 < φ G * G.V := by
  have hu : A.F 0 < (-A.F (-G.b))*fee G := by
    unfold fee
    convert A.node using 1
    ring
  apply lt_of_mul_lt_mul_right _ (block_pos G).le
  calc
    _ < W G*((-A.F (-G.b))*block G)*fee G := by
      linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hu (Wp G)) (block_pos G)]
    _ = φ G*block G*rem G := by rw [Q.touch_eq A,node_eq]
    _ ≤ _ := by
      rw [mul_right_comm (φ G) G.V]
      exact mul_le_mul_of_nonneg_left (rem_le G) (mul_pos (phi_pos G) (block_pos G)).le

theorem upper_E : W G * A.E (-G.b) < φ G * (G.δ + G.V + G.m * G.F * G.ψ Q.σ) := by
  have h := mul_le_mul_of_nonneg_left A.rise (Wp G).le
  rw [Q.slope_identity A] at h
  linarith only [h,Q.upper_fee A,Q.debit]

end Shape

end
end SPR.N8.Shared44
