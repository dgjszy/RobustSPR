import SPR.N9.FourthPair.Root

/-!
# The first root already pays the second charge without a cubic mean
-/

namespace SPR.N9.FourthPair

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 SPR.N8.Shared44.Shape

namespace Tail

variable {G : Geometry} (Q : Tail G)

variable (A : Q.Readings)
include A

theorem raw :
    G.p * ratio G * (1 + G.d) < (1 - G.Δ) ^ 2 * (1 + G.x) ^ 2 * (1 + G.y) := by
  have hd := mul_pos (mul_pos G.pp (rp G)) (add_pos zero_lt_one G.dp)
  have hj := add_pos zero_lt_one G.jp
  have hx := add_pos zero_lt_one G.xp
  have hy := add_pos zero_lt_one G.yp
  have hh : 1 + G.y < (1 + G.K) * (1 + G.N) :=
    (add_lt_add_right G.yK _).trans (lt_mul_of_one_lt_right
      (add_pos zero_lt_one G.Kp) (lt_add_of_pos_right _ G.Np))
  have hw := mul_pos (sq_pos_of_pos (mul_pos hx hy)) (sq_pos_of_pos (sub_pos.mpr G.D1))
  have ht := mul_lt_mul_of_pos_left Q.end_bound hw
  rw [mul_assoc (_^2) (_^2),Q.mass A] at ht
  have hp := mul_pos (mul_pos hj (add_pos zero_lt_one Q.zp)) (add_pos zero_lt_one Q.op)
  apply lt_of_mul_lt_mul_right _ (mul_pos hp hy).le
  linarith only [mul_lt_mul_of_pos_left hh (mul_pos hd hp),ht]

theorem slope_square :
    G.B ^ 2 * ratio G * G.t ^ 2 * G.J < G.p * (G.k ^ 2 * G.t) := by
  have hs := Q.raw A
  have hh : G.B ^ 2 * ratio G * (1 + G.d) < G.p * ((1 + G.x) ^ 2 * (1 + G.y)) := by
    have hv := mul_pos (sq_pos_of_pos (add_pos zero_lt_one G.xp)) (add_pos zero_lt_one G.yp)
    have he := pow_lt_pow_left₀ G.B_s
      (mul_pos G.Bp (sub_pos.mpr G.D1)).le (by decide : (2:ℕ) ≠ 0)
    apply lt_of_mul_lt_mul_left _ G.pp.le
    linarith only [mul_lt_mul_of_pos_left hs (sq_pos_of_pos G.Bp),
      mul_lt_mul_of_pos_right he hv]
  have hx := G.dp
  have hy := G.yp
  unfold Geometry.k Geometry.J Geometry.t
  field_simp
  linarith only [hh]

theorem second :
    G.g * (1 - G.z * G.H) * G.J * G.δ < G.F * G.H * G.l₀ * (1 - G.b) * G.k ^ 2 := by
  have hs := sub_lt_sub_left (mul_lt_mul_of_pos_left (qH G) G.zp) 1
  have h := mul_pos (mul_pos (mul_pos G.Fp G.Hp) G.lp') (sub_pos.mpr G.b1)
  apply lt_of_mul_lt_mul_left _ (mul_pos G.pp G.tpos).le
  have hv := mul_lt_mul_of_pos_left hs
    (mul_pos (mul_pos (mul_pos G.gp G.Jpos) G.δp) (mul_pos G.pp G.tpos))
  linarith only [hv,mul_lt_mul_of_pos_left (Q.slope_square A) h,combined G]

end Tail

end
end SPR.N9.FourthPair

