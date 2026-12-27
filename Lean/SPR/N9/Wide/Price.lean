import SPR.N9.Wide.Shape

/-!
# Normalizing the lower reading and its displaced multiplier
-/
namespace SPR.N9.Wide
noncomputable section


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


namespace Shape

variable {G : Geometry} (Q : Shape G)

def ratio (G : Geometry) := (1-G.i)/(G.i*G.U)

theorem rp (G : Geometry) : 0 < ratio G := div_pos (sub_pos.mpr G.i1)
  (mul_pos G.ip G.Up)

theorem root_read (G : Geometry) : od G (-1) * low G (-1) =
    G.p * ratio G * (1 + G.d) * (1 + G.j) * (1 + G.K) * (1 + G.N) := by
  have hs := G.sp
  have hi := G.ip
  have hc := G.cp
  have he := sub_pos.mpr G.c1
  unfold od low Geometry.p ratio Geometry.U
  field_simp
  ring
end Shape


private theorem truncate {a b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (hh : t ≤ 1) :
    ((a + b) ^ 2 - (max 0 (b - a)) ^ 2) / 4 ≤ ((a + b * t) / 2) ^ 2 / t := by
  rw [le_div_iff₀ ht]
  rcases le_total a b with h | h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    linarith only [sq_nonneg (a-b*t)]
  · rw [max_eq_left (sub_nonpos.mpr h)]
    have hk := (mul_le_of_le_one_right (sq_nonneg b) hh).trans (pow_le_pow_left₀ hb h 2)
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hk)]

variable (G : Geometry)

theorem harmonic :
    ratioZ G = (G.b + G.l₀ + (1 - G.b) * (1 / (1 + G.j))) / 2 := by
  have hy := G.yp
  have hj := G.jp
  have he := cap_pos hj hy
  unfold ratioZ Geometry.l₀ Geometry.J cap
  field_simp
  ring

theorem truncate_bound : G.D ≤ (1 + G.j) * ratioZ G ^ 2 := by
  have hp := add_pos zero_lt_one G.jp
  have h := truncate (a := G.b+G.l₀) (sub_nonneg.mpr G.b1.le)
    (one_div_pos.mpr hp) ((div_le_one hp).mpr (le_add_of_nonneg_right G.jp.le))
  rw [show G.b+G.l₀+(1-G.b) = 1+G.l₀ by ring,
    show 1-G.b-(G.b+G.l₀) = 1-2*G.b-G.l₀ by ring,← harmonic,
    div_div_eq_mul_div,div_one,mul_comm _ (1+G.j)] at h
  exact h

theorem lp : G.l₀ = (1 + G.b * G.y) / (1 + G.y) := by
  have hy := G.yp
  unfold Geometry.l₀ Geometry.J
  field_simp
  ring

theorem reserve :
    (1 + G.b * G.K) * (1 + G.b * G.N) ≤ (1 + G.K) * (1 + G.N) * G.l₀ := by
  have hh : 1+G.b*G.K ≤ (1+G.K)*G.l₀ := by
    rw [lp,← mul_div_assoc,le_div_iff₀ (add_pos zero_lt_one G.yp)]
    linarith only [mul_pos (sub_pos.mpr G.b1) (sub_pos.mpr G.yK)]
  have hp := add_pos zero_lt_one (mul_pos G.bp G.Kp)
  rw [mul_right_comm (1+G.K)]
  exact mul_le_mul hh (add_le_add_right (mul_lt_of_lt_one_left G.Np G.b1).le _)
    (add_pos zero_lt_one (mul_pos G.bp G.Np)).le (hp.le.trans hh)


namespace Shape

variable {G : Geometry} (Q : Shape G)

def multiplier (G : Geometry) := G.p*ratio G*(1+G.d)*shift G^2*ratioX G^2*G.l₀

theorem mult_pos (G : Geometry) : 0 < multiplier G :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos G.pp (rp G))
    (add_pos zero_lt_one G.dp)) (sq_pos_of_pos (shift_pos G))) (sq_pos_of_pos (x_pos G))) G.lp'

theorem keep (G : Geometry) :
    G.D * ((1 + G.b * G.K) * (1 + G.b * G.N)) ≤
      ((1 + G.j) * ratioZ G ^ 2) * ((1 + G.K) * (1 + G.N) * G.l₀) :=
  mul_le_mul (truncate_bound G) (reserve G)
    (mul_pos (add_pos zero_lt_one (mul_pos G.bp G.Kp))
      (add_pos zero_lt_one (mul_pos G.bp G.Np))).le
    (mul_nonneg (add_pos zero_lt_one G.jp).le (sq_nonneg _))
end Shape

end
end SPR.N9.Wide
