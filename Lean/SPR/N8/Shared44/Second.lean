import SPR.N8.Shared44.Root

/-!
# The second joint price from the first root
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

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
  exact mul_lt_mul_of_pos_left G.ul G.qp

variable [T : Q.Tight]
include T

theorem second (A : Q.Readings) :
    27 / 4 * G.g * (1 - G.z * G.H) * G.t * G.J * G.δ <
      G.F * G.H * G.l₀ * (1 - G.b) * (G.P Q.σ) ^ 3 := by
  have hh := sub_lt_sub_left (mul_lt_mul_of_pos_left (qH G) G.zp) 1
  have h := mul_pos (mul_pos (mul_pos G.Fp G.Hp) G.lp') (sub_pos.mpr G.b1)
  have hp := G.pp
  have ht := G.tpos
  have hj := G.Jpos
  have hd := G.δp
  have hg := G.gp
  apply lt_of_mul_lt_mul_left _ hp.le
  refine lt_trans (b := G.p * (27 / 4 * G.g * (1 - G.z * G.q) * G.t * G.J * G.δ)) (by gcongr) ?_
  rw [combined, mul_left_comm G.p]
  apply mul_lt_mul_of_pos_left _ h
  have ha := mul_lt_mul_of_pos_left (Q.sigma_charge A)
    (show (0 : ℝ) < 27 / 4 by norm_num)
  unfold Geometry.P
  linarith only [ha, mul_le_mul_of_nonneg_left (three G.kp (mul_pos G.vp Q.σp)) hp.le]

end Shape

end
end SPR.N8.Shared44
