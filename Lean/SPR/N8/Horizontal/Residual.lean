import SPR.N8.Horizontal.Quadratic

/-!
# The transformed residual quartic and its two affine majorants
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


/-- Independent estimates for the two factors of a transformed residual. -/
structure Residual (F : Frame) where
  m : ℝ
  e : ℝ
  n : ℝ
  g : ℝ
  ep : 0 < e
  gp : 0 < g
  am : F.A ≤ m
  mt : m ≤ 1
  et : e ≤ 1
  inv : m*F.A ≤ e^2
  tn : 1 ≤ n
  ng : n ≤ g
  gh : F.s*g < F.h

namespace Residual

variable {F : Frame} (C : Residual F)

def N := F.s*C.e*C.g

theorem np : 0 < C.N := mul_pos (mul_pos F.sp C.ep) C.gp
theorem nh : C.N < F.h :=
  (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right F.sp.le C.et) C.gp.le).trans_lt C.gh

def value (y z : ℝ) := F.pair y z*quadAt C.m C.e y (F.s*z)*quadAt C.n C.g y (F.s*z)

theorem ceiling {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    C.value y z ≤ F.ceiling y z := by
  have h₁ : quadAt C.m C.e y (F.s*z) ≤ (y+F.s*z)^2 := by
    unfold quadAt
    linarith only [mul_le_mul_of_nonneg_right C.mt
      (mul_nonneg (mul_nonneg hy F.sp.le) hz),
      mul_le_of_le_one_left (sq_nonneg (F.s*z)) (pow_le_one₀ (n := 2) C.ep.le C.et)]
  have h₂ : quadAt C.n C.g y (F.s*z) ≤ (y+F.h*z)^2 := by
    unfold quadAt
    apply le_trans (b := (y+F.s*C.g*z)^2)
    · linarith only [mul_le_mul_of_nonneg_right C.ng
        (mul_nonneg (mul_nonneg hy F.sp.le) hz)]
    · have := F.sp
      have := C.gp
      gcongr
      exact C.gh.le
  have hp : 0 ≤ F.pair y z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs := F.sp
  have hn := zero_le_one.trans C.tn
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ hp) h₂ (by unfold quadAt; positivity)
    (by positivity)

end Residual

end
end SPR.N8.Horizontal
