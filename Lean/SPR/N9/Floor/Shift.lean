import SPR.N9.Floor.Finish
import SPR.N9.Bend.Cut

/-!
# Moving the farthest reciprocal root to zero in the five inequalities
-/
namespace SPR.N9.Floor
noncomputable section

/-- A direct comparison before the affine change, with no division by Z. -/
structure Source where
  Z : ℝ
  H : ℝ
  B : ℝ
  D : ℝ
  X : ℝ
  U : ℝ
  C : ℝ
  b : ℝ
  E : ℝ
  zp : 0 < Z
  zh : Z < H
  hB : H < B
  BD : B < D
  D1 : D < 1
  X1 : 1 < X
  XU : X < U
  UC : U < C
  Cb : C < b
  bE : b < E
  inv : 1 / X - 1 / E < 1 / B - 1
  price : (H - Z) * (1 / (E - B) + (C - X) / ((X - B) * (C - H))) < 1
  first : (1 - D) * (1 - Z) < (1 - B) * (1 - H)
  third : U * (U - H)^2 * (E - U) * (X + 1 - X / E) <
    (C - U) * (U - D) * (U - Z)^2 * E
  second : (b - 1) * (b - X) * b * (b - H)^2 <
    (b - C) * (b - D) * (b - Z)^2 * (b - B)

namespace Source
variable (S : Source)
def scale := 1 - S.Z
def Y (x : ℝ) := (x - S.Z) / S.scale
def low := 1 - (1 - S.Y S.H)^2

theorem B1 : S.B < 1 := S.BD.trans S.D1
theorem h1 : S.H < 1 := S.hB.trans S.B1
theorem z1 : S.Z < 1 := S.zh.trans S.h1
theorem hp : 0 < S.H := S.zp.trans S.zh
theorem Bp : 0 < S.B := S.hp.trans S.hB
theorem U1 : 1 < S.U := S.X1.trans S.XU
theorem C1 : 1 < S.C := S.U1.trans S.UC
theorem b1 : 1 < S.b := S.C1.trans S.Cb
theorem E1 : 1 < S.E := S.b1.trans S.bE
theorem XE : S.X < S.E := S.XU.trans (S.UC.trans (S.Cb.trans S.bE))
theorem UE : S.U < S.E := S.UC.trans (S.Cb.trans S.bE)
theorem sp : 0 < S.scale := sub_pos.mpr S.z1
theorem y1 : S.Y 1 = 1 := div_self S.sp.ne'
theorem pos {x : ℝ} (h : S.Z < x) : 0 < S.Y x := div_pos (sub_pos.mpr h) S.sp
theorem inc {x y : ℝ} (h : x < y) : S.Y x < S.Y y :=
  div_lt_div_of_pos_right (sub_lt_sub_right h _) S.sp
theorem ys {x : ℝ} (h : 1 < x) : x < S.Y x := by
  rw [Y,lt_div_iff₀ S.sp,scale]
  linarith only [mul_pos S.zp (sub_pos.mpr h)]
theorem yh : S.Y S.H < S.H := by
  rw [Y,div_lt_iff₀ S.sp,scale]
  linarith only [mul_pos S.zp (sub_pos.mpr S.h1)]
theorem diff (x y : ℝ) : S.Y x - S.Y y = (x - y) / S.scale := by
  rw [Y,Y,← sub_div,sub_sub_sub_cancel_right]
theorem one (x : ℝ) : S.Y x - 1 = (x - 1) / S.scale := by
  simpa only [S.y1] using S.diff x 1
theorem lowD : S.low < S.Y S.D := by
  have h : (1 - S.D) * S.scale < (1 - S.H)^2 :=
    S.first.trans (by
      rw [sq]
      exact mul_lt_mul_of_pos_right (sub_lt_sub_left S.hB 1) (sub_pos.mpr S.h1))
  have h₁ (x : ℝ) : 1 - S.Y x = (1 - x) / S.scale := by
    simpa only [S.y1] using S.diff 1 x
  rw [low,sub_lt_comm,h₁,h₁]
  have hs := S.sp
  field_simp
  exact h
end Source
end
end SPR.N9.Floor
