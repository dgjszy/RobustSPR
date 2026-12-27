import SPR.N8.Shared44.Slope

/-!
# Lower reading at the first even root with the displacement retained
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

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

variable (A : Q.Readings)

include A

theorem mass :
    ((1 + G.x) * (1 + G.y)) ^ 2 * ((1 - G.Δ) ^ 2 * Q.f (-1)) =
      G.p * ratio G * (1 + G.d) * (1 + G.j) * (1 + G.K) * (1 + G.N) := by
  have h := Q.root_eq A
  rw [root_read] at h
  simpa [Z,sub_eq_add_neg] using h

theorem positive : 0 < Q.f (-1) := by
  have u_0 := G.xp
  have u_1 := G.yp
  have u_2 := G.Kp
  have u_3 := G.Np
  have u_4 := G.jp
  have u_5 := G.dp
  have u_6 := G.pp
  have h := rp G
  have hp := (Q.mass A).trans_gt (by positivity)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (sq_nonneg _)) (sq_nonneg _)

variable [T : Q.Tight]
include T

theorem sigma_raw :
    G.p * ratio G * (1 + G.d) < (1 - G.Δ) ^ 2 * (1 + G.x) ^ 2 * (1 + G.y) ^ 2 * Q.σ := by
  have hm := Q.mass A
  have hd := mul_pos (mul_pos G.pp (rp G)) (add_pos zero_lt_one G.dp)
  have hj := add_pos zero_lt_one G.jp
  have hu := mul_pos hd hj
  have hx := add_pos zero_lt_one G.xp
  have hy := add_pos zero_lt_one G.yp
  have hh : 1+G.y < (1+G.K)*(1+G.N) :=
    (add_lt_add_right G.yK _).trans (lt_mul_of_one_lt_right
      (add_pos zero_lt_one G.Kp) (lt_add_of_pos_right _ G.Np))
  have hw := mul_pos (sq_pos_of_pos (mul_pos hx hy)) (sq_pos_of_pos (sub_pos.mpr G.D1))
  apply lt_of_mul_lt_mul_right _ (mul_pos hj (sq_pos_of_pos hy)).le
  have ht := mul_lt_mul_of_pos_left Q.root hw
  rw [← mul_assoc,← mul_assoc,mul_right_comm _ (1+G.y),
    mul_assoc (_^2) (_^2),hm] at ht
  linarith only [ht,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hh hu) hy]

theorem sigma_charge :
    G.B ^ 2 * ratio G * G.t ^ 2 * G.J < G.p * (G.k ^ 2 * (G.v * Q.σ)) := by
  have hs := Q.sigma_raw A
  have hh : G.B^2*ratio G*(1+G.d) < G.p*((1+G.x)^2*(1+G.y)^2*Q.σ) := by
    have hv := mul_pos (mul_pos (sq_pos_of_pos (add_pos zero_lt_one G.xp))
      (sq_pos_of_pos (add_pos zero_lt_one G.yp))) Q.σp
    have he := pow_lt_pow_left₀ G.B_s
      (mul_pos G.Bp (sub_pos.mpr G.D1)).le (by decide : (2:ℕ) ≠ 0)
    apply lt_of_mul_lt_mul_left _ G.pp.le
    linarith only [mul_lt_mul_of_pos_left hs (sq_pos_of_pos G.Bp),
      mul_lt_mul_of_pos_right he hv]
  have hx := G.dp
  have hy := G.yp
  unfold Geometry.k Geometry.v Geometry.J Geometry.t
  field_simp
  linarith only [hh]

end Shape

end
end SPR.N8.Shared44
