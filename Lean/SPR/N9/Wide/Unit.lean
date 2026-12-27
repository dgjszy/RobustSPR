import SPR.N9.Wide.Price

/-!
# The units and the cubic charges without a first-gap length bound
-/
namespace SPR.N9.Wide
noncomputable section


namespace Shape

variable {G : Geometry} (Q : Shape G)

def fee (G : Geometry) := G.i/(G.i-G.b)*(G.w/(G.b-G.w))/(1+G.b*G.j)
def rem (G : Geometry) := G.w*(G.b-G.c)/((G.b-G.w)*(1-G.c)*G.b)

set_option maxHeartbeats 1100000 in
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
end Shape


namespace Shape

variable {G : Geometry} (Q : Shape G)

def correction (G : Geometry) := G.m+(1-G.m)/G.k

theorem correction_eq (G : Geometry) : correction G = ratioX G / G.u := by
  have hu := G.up
  have hx := G.xp
  have ht := G.tpos
  unfold correction Geometry.k Geometry.m ratioX
  field_simp
  unfold Geometry.u
  ring

theorem units (G : Geometry) :
    W G * multiplier G * G.H = G.g * correction G ^ 2 * G.b * (1 - G.b) := by
  have hh := G.pq
  have ht : G.t*(1+G.d) = 1 := by
    rw [Geometry.t,div_mul_cancel₀ _ (add_pos zero_lt_one G.dp).ne']
  have hb : G.B = G.z*G.q/G.b*shift G := rfl
  have hi := G.ip
  have hz := G.zp
  have hp := G.Up
  have hu := G.up
  have hv := G.bp
  rw [correction_eq,Geometry.g,Geometry.amp,hb]
  calc
    _ = (G.p*(1-G.z*G.q))*(G.t*(1+G.d))*(G.U/G.u)*
      (ratio G*shift G^2*ratioX G^2*G.l₀*G.H) := by
      unfold W multiplier
      ring
    _ = _ := by
      rw [hh,ht,Geometry.H,ratio]
      field_simp
end Shape


namespace Shape

variable {G : Geometry} (Q : Shape G)

/-- Three-term arithmetic-geometric mean with the first two entries equal. -/
theorem three {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    27 / 4 * x ^ 2 * y ≤ (x + y) ^ 3 := by
  linarith only [mul_nonneg (sq_nonneg (x - 2 * y)) (add_pos (mul_pos
    (show 0 < (4 : ℝ) by norm_num) hx) hy).le]

theorem combined (G : Geometry) :
    G.p * (27 / 4 * G.g * (1 - G.z * G.q) * G.t * G.J * G.δ) =
    (G.F * G.H * G.l₀ * (1 - G.b)) * (27 / 4 * (G.B ^ 2 * ratio G * G.t ^ 2 * G.J)) := by
  have h := G.pq
  have hz := G.zp
  have hb := G.bp
  have hi := G.ip
  have hu := G.up
  have ht := G.Up
  have hh : G.p * (27 / 4 * G.g * (1 - G.z * G.q) * G.t * G.J * G.δ) =
      (G.p * (1 - G.z * G.q)) * (27 / 4 * G.g * G.t * G.J * G.δ) := by ring
  rw [hh, h]
  unfold Geometry.g Geometry.amp Geometry.δ Geometry.F Geometry.H ratio
  field_simp

theorem qH (G : Geometry) : G.q < G.H := by
  rw [Geometry.H, lt_div_iff₀ G.up]
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_left G.tj (sub_pos.mpr G.b1)) _) G.qp
end Shape

end
end SPR.N9.Wide
