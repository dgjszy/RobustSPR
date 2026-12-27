import SPR.N9.Wide.Node

/-!
# The quadratic mass survives removal of the three remote factors
-/
namespace SPR.N9.Wide
noncomputable section

open Shape
namespace Tail
variable {G : Geometry} (Q : Tail G)

def base (G : Geometry) := G.p * ratio G * (1+G.d) * (1+G.j) * (1+G.K) * (1+G.N)

theorem bp (G : Geometry) : 0 < base G :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos G.pp (rp G))
    (add_pos zero_lt_one G.dp)) (add_pos zero_lt_one G.jp))
      (add_pos zero_lt_one G.Kp)) (add_pos zero_lt_one G.Np)

def atRoot := ((1+G.x)*(1+G.y))^2*((1-G.Δ)^2*Q.f (-1))

variable (A : Q.Readings)
include A

theorem mass :
    ((1 + G.x) * (1 + G.y)) ^ 2 * ((1 - G.Δ) ^ 2 * Q.full (-1)) =
      G.p * ratio G * (1 + G.d) * (1 + G.j) * (1 + G.K) * (1 + G.N) * ((1 + Q.ζ) * (1 + Q.o)) := by
  have h := Q.root_eq A
  rw [root_read] at h
  simpa only [Z,tail,mul_neg_one,sub_neg_eq_add,← sub_eq_add_neg] using h

theorem transport :
    Q.atRoot * (1 - Q.μ) = base G * ((1 + Q.ζ) * (1 + Q.o)) := by
  rw [← show ((1+G.x)*(1+G.y))^2*((1-G.Δ)^2*Q.full (-1)) =
    base G * ((1 + Q.ζ) * (1 + Q.o)) from Q.mass A]
  unfold atRoot full
  ring

theorem positive : 0 < Q.atRoot := by
  have hh := (Q.transport A).trans_gt
    (mul_pos (bp G) (mul_pos (add_pos zero_lt_one Q.zp) (add_pos zero_lt_one Q.op)))
  exact pos_of_mul_pos_left hh (sub_pos.mpr Q.m1).le

theorem improve : base G * (1+G.b*Q.o) ≤ Q.atRoot * (1-G.b*Q.μ) := by
  have hh : 1+G.b*Q.o ≤ (1 + Q.ζ) * (1 + Q.o) :=
    (add_le_add_right (mul_lt_of_lt_one_left Q.op G.b1).le _).trans
      (le_mul_of_one_le_left (add_pos zero_lt_one Q.op).le (le_add_of_nonneg_right Q.zp.le))
  refine (mul_le_mul_of_nonneg_left hh (bp G).le).trans ?_
  rw [← Q.transport A]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_lt_of_lt_one_left Q.mp G.b1).le _)
    (Q.positive A).le

theorem weak_mass : base G ≤ Q.atRoot :=
  (le_mul_of_one_le_right (bp G).le (le_add_of_nonneg_right (mul_pos G.bp Q.op).le)).trans
    ((Q.improve A).trans (mul_le_of_le_one_right (Q.positive A).le
      (sub_le_self _ (mul_pos G.bp Q.mp).le)))

variable [T : Q.toShape.Tight]
include T

theorem sigma_raw :
    G.p * ratio G * (1 + G.d) < (1 - G.Δ) ^ 2 * (1 + G.x) ^ 2 * (1 + G.y) ^ 2 * Q.σ := by
  have hm := Q.weak_mass A
  unfold base atRoot at hm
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
  have ht := mul_lt_mul_of_pos_left Q.toShape.root hw
  rw [← mul_assoc,← mul_assoc,mul_right_comm _ (1+G.y),
    mul_assoc (_^2) (_^2)] at ht
  have ht := (mul_le_mul_of_nonneg_right hm hy.le).trans_lt ht
  linarith only [ht,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hh hu) hy]

theorem sigma_charge :
    G.B ^ 2 * ratio G * G.t ^ 2 * G.J < G.p * (G.k ^ 2 * (G.v * Q.σ)) := by
  have hs := Q.sigma_raw A
  have hh : G.B^2*ratio G*(1+G.d) < G.p*((1+G.x)^2*(1+G.y)^2*Q.σ) := by
    have hv := mul_pos (mul_pos (sq_pos_of_pos (add_pos zero_lt_one G.xp))
      (sq_pos_of_pos (add_pos zero_lt_one G.yp))) Q.toShape.σp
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

end Tail

end
end SPR.N9.Wide
