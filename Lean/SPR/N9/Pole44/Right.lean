import SPR.N9.Pole44.Charges

/-!
# Keeping the raw gain and testing every interior frequency
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 Polynomial
open SPR.N8.Shared44.Shape
variable {G : Geometry} (Q : Shape G)

variable [T : Q.Tight]
include T

/-- Before the cubic mean, the same charge bounds the unused part of P. -/
theorem raw (A : Input Q) :
    G.g * (1 - G.z * G.H) * G.t * G.J * G.δ <
      G.F * G.H * G.l₀ * (1 - G.b) * (G.k^2 * (G.P Q.σ - G.k)) := by
  have he := mul_lt_mul_of_pos_left (sigma_charge Q A)
    (mul_pos (mul_pos (mul_pos G.Fp G.Hp) G.lp') (sub_pos.mpr G.b1))
  have hh := sub_lt_sub_left (mul_lt_mul_of_pos_left (qH G) G.zp) 1
  have hp := G.pp
  have ht := G.tpos
  have hj := G.Jpos
  have hd := G.δp
  have hg := G.gp
  refine lt_trans (b := G.g * (1 - G.z * G.q) * G.t * G.J * G.δ) (by gcongr) ?_
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold Geometry.P
  linarith only [he,combined G]

theorem interior (A : Input Q) {t : ℝ} (ht : 0 < t) (hd : G.d * t < 1) :
    ((1-G.w)*G.θ) * (1 + t / G.c) * (1 - G.d * t) <
      (1 + t) ^ 2 * (1 - G.x * t) ^ 2 * (1 - G.y * t) * Q.parabola t := by
  have hx := (mul_lt_mul_of_pos_right G.xd ht).trans hd
  have hy := (mul_lt_mul_of_pos_right G.yx ht).trans hx
  have hj := (mul_lt_mul_of_pos_right (jp G) ht).trans hy
  have hp := sub_pos.mpr hd
  have hh := sub_pos.mpr hy
  have he := sub_pos.mpr hj
  have hs := mul_pos (mul_pos (mul_pos (sub_pos.mpr G.w1) (theta G))
    (add_pos zero_lt_one (div_pos ht G.cp))) hp
  have h₁ := A.window t ht hd
  have ha : ((1-G.w)*G.θ)*(1+t/G.c)*(1-G.d*t)*(1-G.j*t) < Q.Z t := by
    linarith only [h₁]
  have hq := add_pos zero_lt_one (mul_pos G.Δp ht)
  have hu := mul_pos (sq_pos_of_pos hq) (sq_pos_of_pos (sub_pos.mpr hx))
  have h₃ := mul_lt_mul_of_pos_left
    (Q.upper (by linarith only [ht]) hh ht.ne') (mul_pos hu hh)
  have h₄ : ((1-G.w)*G.θ)*(1+t/G.c)*(1-G.d*t) <
      (1+G.Δ*t)^2*(1-G.x*t)^2*(1-G.y*t)*Q.parabola t := by
    apply lt_of_mul_lt_mul_right _ he.le
    unfold Z at ha
    linarith only [ha,h₃]
  have hm := pos_of_mul_pos_right (lt_trans hs h₄) (mul_pos hu hh).le
  exact h₄.trans_le (by
    have hl := mul_lt_of_lt_one_left ht G.D1
    gcongr)
end
end SPR.N9.Pole44
