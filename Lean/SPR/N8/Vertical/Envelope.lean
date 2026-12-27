import SPR.N8.Vertical.Scale

/-!
# A joint bound for the two residual quadratics
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Scale

variable (F : Scale)

theorem major {N : ℝ} (hn : F.s * F.C.n ≤ N) (hg : F.C.N ≤ N)
    {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    F.C.value y z ≤ F.toFrame.pair y z * (y + F.C.e * (F.s * z)) ^ 2 * (y + N * z) ^ 2 := by
  have h₁ : quadAt F.C.m F.C.e y (F.s*z) ≤ (y+F.C.e*(F.s*z))^2 := by
    unfold quadAt
    linarith only [mul_le_mul_of_nonneg_right F.hm (mul_nonneg (mul_nonneg hy F.sp.le) hz)]
  have h₂ : quadAt F.C.n F.C.g y (F.s*z) ≤ (y+N*z)^2 := by
    unfold quadAt
    have hb := pow_le_pow_left₀ (mul_pos F.sp F.C.gp).le hg 2
    unfold Residual.N at hb
    linarith only [mul_le_mul_of_nonneg_right hn (mul_nonneg hy hz),
      mul_le_mul_of_nonneg_right hb (sq_nonneg z)]
  have h₃ : 0 ≤ F.C.m := (half_pos (add_pos F.AP F.bp)).le.trans F.me
  have h₄ : 0 ≤ F.toFrame.pair y z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have := F.sp
  unfold Residual.value
  exact (mul_le_mul_of_nonneg_left h₂
    (mul_nonneg h₄ (by unfold quadAt; positivity))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ h₄) (sq_nonneg _))

end Scale

end
end SPR.N8.Vertical
