import SPR.N8.Projection445.Contact

/-!
# Scale changes at the first contact without a bound on the signed projection
-/

namespace SPR.N8.Projection445

noncomputable section

open Scale44 Shared44

namespace Profile

variable (P : Profile)

open Shared44.Shape

def gain (G : Geometry) := (1 - G.a * G.Δ) / (1 - G.Δ)
def feeA (G : Geometry) := (1 + G.a * G.x) / (1 + G.x)
def feeB (G : Geometry) := (1 + G.a * G.y) / (1 + G.y)

theorem gain_pos (G : Geometry) : 0 < gain G :=
  div_pos (sub_pos.mpr ((mul_lt_of_lt_one_right G.ap G.D1).trans G.a1)) (sub_pos.mpr G.D1)
theorem feeA_pos (G : Geometry) : 0 < feeA G :=
  div_pos (add_pos zero_lt_one (mul_pos G.ap G.xp)) (add_pos zero_lt_one G.xp)
theorem feeB_pos (G : Geometry) : 0 < feeB G :=
  div_pos (add_pos zero_lt_one (mul_pos G.ap G.yp)) (add_pos zero_lt_one G.yp)

theorem reserveA (G : Geometry) :
    (1 + G.a * G.K) * (1 + G.a * G.N) ≤ (1 + G.K) * (1 + G.N) * feeB G := by
  have hh : 1 + G.a * G.K ≤ (1 + G.K) * feeB G := by
    rw [feeB, ← mul_div_assoc, le_div_iff₀ (add_pos zero_lt_one G.yp)]
    linarith only [mul_pos (sub_pos.mpr G.a1) (sub_pos.mpr G.yK)]
  have hp := add_pos zero_lt_one (mul_pos G.ap G.Kp)
  rw [mul_right_comm (1 + G.K)]
  exact mul_le_mul hh (add_le_add_right (mul_lt_of_lt_one_left G.Np G.a1).le _)
    (add_pos zero_lt_one (mul_pos G.ap G.Np)).le (hp.le.trans hh)

def weight (G : Geometry) :=
  G.p * ratio G * (1 + G.d) * gain G ^ 2 * feeA G ^ 2 * feeB G

theorem weight_pos (G : Geometry) : 0 < weight G :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos G.pp (rp G))
    (add_pos zero_lt_one G.dp)) (sq_pos_of_pos (gain_pos G)))
      (sq_pos_of_pos (feeA_pos G))) (feeB_pos G)

theorem first_floor :
    weight P.G * (P.g P.G.a * ((1 + P.G.a * P.G.K) * (1 + P.G.a * P.G.N))) ≤
      P.Q.Z (-P.G.a) := by
  let G := P.G
  have hm := P.Q.mass P.A
  have hy := add_pos zero_lt_one G.yp
  have hx := add_pos zero_lt_one G.xp
  have ht := sub_pos.mpr G.D1
  let M := ((1 + G.a * G.x) * (1 + G.a * G.y)) ^ 2 * (1 - G.a * G.Δ) ^ 2
  calc
    _ ≤ weight G * (P.g G.a * ((1 + G.K) * (1 + G.N) * feeB G)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (reserveA G) (P.gp G.a))
        (weight_pos G).le
    _ = (G.p * ratio G * (1 + G.d) * (1 + G.j) * (1 + G.K) * (1 + G.N)) *
        (feeA G * feeB G * gain G) ^ 2 * (P.Q.f (-G.a) * P.V) := by
      rw [P.g_alt]
      unfold weight
      dsimp only [G]
      ring
    _ = M * (P.Q.f (-1) * P.V) * P.Q.f (-G.a) := by
      change ((1 + G.x) * (1 + G.y)) ^ 2 * _ = G.p * ratio G * _ * _ * _ * _ at hm
      rw [← hm]
      unfold M feeA feeB gain
      change ((1 + G.x) * (1 + G.y)) ^ 2 * ((1 - G.Δ) ^ 2 * P.Q.f (-1)) * _ * _ = _
      field_simp
    _ = _ := by
      rw [P.unit]
      unfold M G Shape.Z
      ring



theorem payment (H : P.Touch) :
    W P.G * weight P.G * P.g P.G.a < P.G.a * P.G.z * P.roof := by
  let G := P.G
  have hu := (mul_le_mul_of_nonneg_left P.first_floor (Wp P.G).le).trans_lt (P.cost H)
  have hp := mul_pos (add_pos zero_lt_one (mul_pos G.ap G.Kp))
    (add_pos zero_lt_one (mul_pos G.ap G.Np))
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [hu]

end Profile

end
end SPR.N8.Projection445
