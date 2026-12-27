import SPR.N8.Scale44.Gain
import SPR.N8.Price44.Inputs

/-!
# Model for the common-slope tests
-/

namespace SPR.N8.Scale44

open Polynomial

noncomputable section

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

/-- The charges still to be supplied by the shared quadratic and the remaining window. -/
structure Charges (σ : ℝ) : Prop where
  pos : 0 < σ
  lt : σ < 1
  first : G.g*G.D*(G.m+(1-G.m)/G.k)^2 <
    G.H*(G.δ+G.V+G.m*G.F*G.ψ σ)
  second : 27/4*G.g*(1-G.z*G.H)*G.t*G.J*G.δ <
    G.F*G.H*G.l₀*(1-G.b)*(G.P σ)^3
  sign : 0 < G.J₃ σ
  cubic : 9*G.θ*(1-2*G.t/3)^5*(1+2*G.δ/(3*G.m*G.F))*(1+G.J₂)^2 <
    4*G.J₂*(G.J₃ σ)^3

end Geometry

end
end SPR.N8.Scale44
