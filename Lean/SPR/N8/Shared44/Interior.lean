import SPR.N8.Shared44.Second

/-!
# Read the odd window at a positive interior point
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

namespace Shape

variable {G : Geometry} (Q : Shape G)

theorem theta (G : Geometry) : 0 < G.θ :=
  mul_pos (sub_pos.mpr ((div_lt_one G.ip).mpr G.wi))
    (add_pos zero_lt_one (mul_pos G.wp G.yp))

variable [T : Q.Tight]
include T

theorem interior (A : Q.Readings) {t : ℝ} (ht : 0 < t) (hd : G.d * t < 1) :
    G.θ * (1 + t / G.c) * (1 - G.d * t) <
      (1 + t) ^ 2 * (1 - G.x * t) ^ 2 * (1 - G.y * t) * Q.parabola t := by
  have hx := (mul_lt_mul_of_pos_right G.xd ht).trans hd
  have hy := (mul_lt_mul_of_pos_right G.yx ht).trans hx
  have hj := (mul_lt_mul_of_pos_right (jp G) ht).trans hy
  have hp := sub_pos.mpr hd
  have hh := sub_pos.mpr hy
  have he := sub_pos.mpr hj
  have hs := mul_pos (mul_pos (theta G) (add_pos zero_lt_one (div_pos ht G.cp))) hp
  have h₁ := A.window t ht hd
  have h₂ := mul_lt_mul_of_pos_right
    (lt_add_of_pos_right (1:ℝ) (div_pos ht G.sp)) (mul_pos hs he)
  have ha : G.θ*(1+t/G.c)*(1-G.d*t)*(1-G.j*t) < Q.Z t := by
    unfold od at h₁
    linarith only [h₁,h₂]
  have hq := add_pos zero_lt_one (mul_pos G.Δp ht)
  have hu := mul_pos (sq_pos_of_pos hq) (sq_pos_of_pos (sub_pos.mpr hx))
  have h₃ := mul_lt_mul_of_pos_left
    (Q.upper (by linarith only [ht]) hh ht.ne') (mul_pos hu hh)
  have h₄ : G.θ*(1+t/G.c)*(1-G.d*t) <
      (1+G.Δ*t)^2*(1-G.x*t)^2*(1-G.y*t)*Q.parabola t := by
    apply lt_of_mul_lt_mul_right _ he.le
    unfold Z at ha
    linarith only [ha,h₃]
  have hm := pos_of_mul_pos_right (lt_trans hs h₄) (mul_pos hu hh).le
  exact h₄.trans_le (by
    have hl := mul_lt_of_lt_one_left ht G.D1
    gcongr)

end Shape

end
end SPR.N8.Shared44
