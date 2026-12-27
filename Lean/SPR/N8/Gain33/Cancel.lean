import SPR.N8.Gain33.Value

/-!
# The pole cancellation and the strict square comparison
-/

namespace SPR.N8.Gain33

noncomputable section

open GainTables33 Gram

namespace Scene

variable {B : Scene} {g : ℝ} (H : B.Valid) (C : B.Clash g)

include H C

theorem cancel :
    (B.I g - B.J g - B.Z g) * ((B.D + g) * B.t * B.U) =
    (B.L + g) * B.S g * (B.U * B.t - g * (B.U + B.L)) -
      B.L * B.t * (B.U - g) / B.n -
      B.j * g * B.t * (B.U * (B.L + B.D + g) + B.L * B.D) := by
  have hu := H.Up
  have ht := H.tp
  have hd := add_pos H.dp C.gp
  have hn := H.np
  rw [I, J, Z, H.balance C.gp]
  field_simp
  unfold L
  ring

omit C in
theorem cross :
    B.J g * B.Z g * ((B.D + g) * B.t * B.U) ^ 2 =
    ((B.L + g) * B.S g * (B.U + B.L) * (B.D + g)) *
      (g * B.j * B.U * B.t * (B.D + g)) := by
  have hu := H.Up
  have ht := H.tp
  rw [J, Z]
  field_simp

theorem jp : 0 < B.J g :=
  div_pos (mul_pos (mul_pos C.sp C.gp) (add_pos one_pos (div_pos H.lp H.Up))) H.tp

theorem zp : 0 < B.Z g := mul_pos H.jp (add_pos H.lp C.gp)

theorem ip : 0 < B.I g := by
  have h := (add_pos (Real.sqrt_pos.mpr (jp H C))
    (Real.sqrt_pos.mpr (zp H C))).trans C.root
  exact Real.sqrt_pos.mp h

theorem strict : 2 * Real.sqrt (B.J g * B.Z g) < B.I g - B.J g - B.Z g := by
  have hj := jp H C
  have hz := zp H C
  have h := pow_lt_pow_left₀ C.root
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (show (2 : ℕ) ≠ 0 by decide)
  rw [add_sq, Real.sq_sqrt hj.le, Real.sq_sqrt hz.le, Real.sq_sqrt (ip H C).le] at h
  rw [Real.sqrt_mul hj.le]
  linarith only [h]

theorem scaled {d w p q : ℝ} (hd : 0 < d) (hw : w = (B.I g - B.J g - B.Z g) * d)
    (hp : p * q = B.J g * B.Z g * d ^ 2) : 2 * Real.sqrt (p * q) < w := by
  rw [hw, hp, Real.sqrt_mul (mul_pos (jp H C) (zp H C)).le, Real.sqrt_sq hd.le, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (strict H C) hd

end Scene

end
end SPR.N8.Gain33
