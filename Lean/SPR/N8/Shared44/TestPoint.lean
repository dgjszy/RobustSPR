import SPR.N8.Shared44.Interior

/-!
# Fixed two-thirds test in the open odd window
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

namespace Shape

variable {G : Geometry} (Q : Shape G)

def gap (G : Geometry) := 1 - 2 * G.t / 3
def test (G : Geometry) := (2 * G.t / 3) / gap G
def free (G : Geometry) := 1 - 2 * G.k / 3
def value := (1 - Q.σ) + Q.σ * G.J₂ ^ 2

theorem gap_pos (G : Geometry) : 0 < gap G := by
  unfold gap
  linarith only [G.tj, G.J1]

theorem test_pos (G : Geometry) : 0 < test G :=
  div_pos (by have := G.tpos; positivity) (gap_pos G)

theorem base (G : Geometry) : (1 + test G) * gap G = 1 := by
  rw [test, add_mul, div_mul_cancel₀ _ (gap_pos G).ne', gap]
  ring

theorem step (G : Geometry) (x : ℝ) :
    (1 - x * test G) * gap G = 1 - 2 * ((1 + x) * G.t) / 3 := by
  rw [test, sub_mul, mul_assoc, div_mul_cancel₀ _ (gap_pos G).ne', gap]
  ring

theorem at_d (G : Geometry) : (1 - G.d * test G) * gap G = 1 / 3 := by
  rw [step, Geometry.t, mul_one_div, div_self (add_pos zero_lt_one G.dp).ne']
  norm_num

theorem at_c (G : Geometry) :
    (1 + test G / G.c) * gap G = 1 + 2 * G.δ / (3 * G.m * G.F) := by
  have hc := G.cp
  have he := sub_pos.mpr G.c1
  have hu := G.up
  have hb := G.bp
  rw [test, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ (gap_pos G).ne']
  unfold gap Geometry.δ Geometry.m Geometry.F Geometry.U
  field_simp
  ring

theorem at_y (G : Geometry) : (1 - G.y * test G) * gap G = G.J₂ := by
  rw [step, Geometry.J₂, Geometry.v, Geometry.J, div_div_eq_mul_div, div_one, mul_comm G.t]

theorem at_x (G : Geometry) : (1 - G.x * test G) * gap G = free G := step G G.x

theorem at_parabola : Q.parabola (test G) * (gap G) ^ 2 = Q.value := by
  unfold parabola value
  rw [add_mul, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow, base, at_y, one_pow, mul_one]

theorem inside (G : Geometry) : G.d * test G < 1 :=
  sub_pos.mp (pos_of_mul_pos_left ((at_d G).trans_gt (by norm_num)) (gap_pos G).le)

theorem positive_j (G : Geometry) : 0 < G.J₂ := by
  unfold Geometry.J₂
  linarith only [G.vk, G.kl]

theorem positive_free (G : Geometry) : 0 < free G := by
  unfold free
  linarith only [G.kl]

variable [T : Q.Tight]
include T

theorem positive_value : 0 < Q.value :=
  add_pos (sub_pos.mpr Q.σ1) (mul_pos Q.σp (sq_pos_of_pos (positive_j G)))

theorem combined_test (A : Q.Readings) :
    G.θ * (1 + 2 * G.δ / (3 * G.m * G.F)) * (1 / 3) * (gap G) ^ 5 <
      (free G) ^ 2 * G.J₂ * Q.value := by
  rw [← at_c G, ← at_d G, ← at_x, ← at_y, ← Q.at_parabola]
  have h := Q.interior A (test_pos G) (inside G)
  convert mul_lt_mul_of_pos_right h (pow_pos (gap_pos G) 7) using 1
  · ring
  · have he : (1 + test G) ^ 2 * gap G ^ 2 = 1 := by rw [← mul_pow, base, one_pow]
    linear_combination -((1 - G.x * test G) ^ 2 * (1 - G.y * test G) *
      Q.parabola (test G) * gap G ^ 5) * he

end Shape

end
end SPR.N8.Shared44
