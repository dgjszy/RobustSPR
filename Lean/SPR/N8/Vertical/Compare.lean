import SPR.N8.Vertical.Sheets
import SPR.N8.Vertical.Cubic

/-!
# Affine lower bounds for the two residual radii

A pair of lower affine factors cannot have a nonnegative product
at both b and w. Only the readings at 0,r,j and the signs at b,u,w
are needed for this conclusion.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

namespace Sheets

variable {S Q : ℝ[X]} (P : Sheets S Q)

def probe (X₁ X₂ : ℝ) (s t : ℝ) :=
  line P.toLayout t - P.scale * pair P.toLayout t * (X₁ - s * t) * (X₂ - t)

theorem probe_bound {X₁ X₂ s t : ℝ} (h : four P.toLayout t = 0 ∨ t = 0)
    (ht : 0 ≤ t) (hl : 0 ≤ line P.toLayout t)
    (e₁ : (X₁ - s * t) ^ 2 ≤ P.L.val t) (e₂ : (X₂ - t) ^ 2 ≤ P.M.val t) :
    0 ≤ P.probe X₁ X₂ s t := by
  apply sub_nonneg.mpr
  apply le_of_sq_le_sq _ hl
  rw [P.reading h]
  simp only [mul_pow]
  rw [mul_assoc (P.scale^2*_)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul e₁ e₂ (sq_nonneg _) (P.L.nn ht))
    (mul_nonneg (sq_nonneg P.scale) (sq_nonneg (pair P.toLayout t)))).trans_eq (by ring)
  
theorem probe_zero {X₁ X₂ s : ℝ} (h₁ : X₁ ^ 2 = P.L.p) (h₂ : X₂ ^ 2 = P.M.p)
    (p₁ : 0 < X₁) (p₂ : 0 < X₂) : P.probe X₁ X₂ s 0 = 0 := by
  have hb := P.bp
  have ha := P.ap
  have hw := P.wp
  have hy := P.yp
  have hu := P.up
  have hv := P.vp
  have hs := P.scale_pos
  have he := P.reading (.inr rfl)
  simp only [Pair.val,quad,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_zero,
    zero_add] at he
  unfold probe
  apply sub_eq_zero.mpr
  rw [← sq_eq_sq₀ (by unfold line; simp only [sub_zero]; positivity)
    (by unfold pair; simp only [sub_zero, mul_zero]; positivity)]
  simp only [mul_zero,sub_zero,mul_pow,h₁,h₂]
  simp only [pair,line,sub_zero] at *
  convert he using 1
  ring

end Sheets

end
end SPR.N8.Vertical
