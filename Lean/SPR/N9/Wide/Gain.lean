import SPR.N9.Wide.Room

/-!
# Common-slope coordinates keeping only the sign-free gain from Scale44
-/
namespace SPR.N9.Wide
noncomputable section

namespace Geometry

variable (G : Geometry)

/-- Gain from retaining the true first double root. -/
def B := G.z*G.q/G.b*((1-G.b*G.Δ)/(1-G.Δ))
def amp := (1-G.i)/G.i*(G.B^2/G.z)
def g := G.amp*G.l₀^2

theorem zpq : G.z * G.q / G.b = (G.s - 1) / (G.s - G.b) := by
  have hz := G.zp
  have hb := G.bp
  have hs := sub_pos.mpr G.bs
  unfold q
  field_simp

theorem lq : (1 - G.z * G.q) = (1 - G.b) * G.s / (G.s - G.b) := by
  have hz := G.zp
  have hs := sub_pos.mpr G.bs
  unfold q
  field_simp
  ring

theorem pq : G.p * (1 - G.z * G.q) = G.z * G.q * (1 - G.b) / G.b := by
  have hz := G.zp
  have hs := sub_pos.mpr G.bs
  have hb := G.bp
  have ht := G.sp
  rw [G.lq,p,q]
  field_simp

theorem B1 : 1 < G.B := by
  rw [B,G.zpq,div_mul_div_comm]
  have he := (div_lt_iff₀ G.sp).mp G.Dp
  rw [one_lt_div (mul_pos (sub_pos.mpr G.bs) (sub_pos.mpr G.D1))]
  linarith only [mul_pos (sub_pos.mpr G.b1) (sub_pos.mpr he)]

theorem Bp : 0 < G.B := zero_lt_one.trans G.B1

theorem amp_pos : 0 < G.amp :=
  mul_pos (div_pos (sub_pos.mpr G.i1) G.ip) (div_pos (sq_pos_of_pos G.Bp) G.zp)

theorem gp : 0 < G.g := mul_pos G.amp_pos (sq_pos_of_pos G.lp')

theorem B_s : G.B * (1 - G.Δ) < G.p := by
  have ht := sub_pos.mpr G.D1
  have hs := sub_pos.mpr G.bs
  have hp := G.sp
  have he := (div_lt_iff₀ G.sp).mp G.Dp
  rw [B,G.zpq,mul_assoc,div_mul_cancel₀ _ ht.ne',p]
  field_simp
  linarith only [mul_pos (mul_pos (sub_pos.mpr G.s1) G.bp) (sub_pos.mpr he)]

theorem offset_identity :
    G.B - G.z * (G.m0 + G.q / G.b * (1 + (G.a - G.b) * G.m0)) = G.z * G.m0 * (G.B - 1) := by
  have h := sub_pos.mpr ((mul_lt_of_lt_one_right G.ap G.D1).trans G.a1)
  have h' : 0 < 1-G.Δ*G.a := by rwa [mul_comm]
  have hb := G.bp
  have ht := sub_pos.mpr G.D1
  unfold B m0
  field_simp
  unfold a
  ring

theorem m0p : 0 < G.m0 := div_pos G.Δp
  (sub_pos.mpr ((mul_lt_of_lt_one_right G.ap G.D1).trans G.a1))

theorem m0z : G.z * G.m0 < 1 := by
  have h := sub_pos.mpr ((mul_lt_of_lt_one_right G.ap G.D1).trans G.a1)
  rw [m0,← mul_div_assoc,div_lt_one h,a]
  linarith only [G.D1]

theorem base : 1 < G.B ^ 2 := one_lt_pow₀ G.B1 (by decide)

theorem g₁ : G.l₀ ^ 2 ≤ G.g * G.i := by
  have hi := G.ip
  have hz := G.zp
  have hl := G.lp'
  unfold g amp
  field_simp
  linarith only [G.ia,mul_pos (sub_pos.mpr G.i1) (sub_pos.mpr G.base),G.az]
end Geometry

namespace Geometry

variable (G : Geometry)

def P (σ : ℝ) := G.k+G.v*σ
def θ := (1-G.w/G.i)*(1+G.w*G.y)
def D := ((1+G.l₀)^2-(max 0 (1-2*G.b-G.l₀))^2)/4
def ψ (σ : ℝ) := max 0 (2*G.P σ+G.t/G.i-(1+3*G.t))
def J₂ := 1-2*G.v/3
def J₃ (σ : ℝ) := 2+G.J₂-(1+G.J₂)*(2*G.P σ/3)

theorem kl : G.k < 1 := by
  rw [k,t,← mul_div_assoc,mul_one,div_lt_one (add_pos zero_lt_one G.dp)]
  exact add_lt_add_right G.xd _

theorem vk : G.v < G.k := by
  rw [v,J,div_div_eq_mul_div,div_one,k,mul_comm]
  exact mul_lt_mul_of_pos_right (add_lt_add_right G.yx _) G.tpos

theorem vp : 0 < G.v := div_pos G.tpos G.Jpos
theorem kp : 0 < G.k := G.vp.trans G.vk

theorem δ1 : G.δ < 1 := by
  rw [δ,div_lt_one G.up,u]
  linarith only [mul_lt_of_lt_one_right G.bp (G.tj.trans G.J1)]

theorem m_eq : 1 - (1 - G.b) * G.δ = G.m := by
  have hu := G.up
  unfold m δ
  field_simp
  unfold u
  ring

theorem f_bound : G.F ≤ 1 / (1 - G.b) := by
  rw [F,U,div_div,div_le_div_iff₀
    (mul_pos (sub_pos.mpr G.c1) G.bp) (sub_pos.mpr G.b1)]
  linarith only [G.cb]

theorem te : G.t * (1 - (1 - G.b) * G.δ) = G.b * G.δ := by
  rw [G.m_eq,m,δ]
  ring

theorem we : G.w * (1 + G.b * G.V) = G.b * G.V := by
  have hb := G.bp
  have hw := sub_pos.mpr G.w1
  unfold V
  field_simp
  ring

theorem l_eq : 1 - (1 - G.b) * (1 - G.J) = G.l₀ := by unfold l₀; ring
theorem u_eq : 1 - (1 - G.b) * (1 - G.t) = G.u := by unfold u; ring

theorem y_eq : (1 - G.J) / G.J = G.y := by
  have hp := G.yp
  unfold J
  field_simp
  ring

theorem alpha_eq :
    1 - (G.i - G.w) * (1 - G.J) / (G.J + G.w * (1 - G.J)) = G.alpha := by
  have u_0 := G.yp
  have u_1 := G.wp
  have hj : 1-G.J = G.y*G.J := (div_eq_iff G.Jpos.ne').mp G.y_eq
  have he : G.J+G.w*(1-G.J) = (1+G.w*G.y)*G.J := by rw [hj]; ring
  rw [he,hj,← mul_assoc,mul_div_mul_right _ _ G.Jpos.ne',alpha]

theorem theta_eq : (1 - G.w / G.i) * (1 + G.w * (1 - G.J) / G.J) = G.θ := by
  rw [mul_div_assoc,G.y_eq,θ]

end Geometry

end
end SPR.N9.Wide
