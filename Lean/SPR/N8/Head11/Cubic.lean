import SPR.N8.Slope.Stationary

/-!
# Concavity of the middle reading of the common cubic
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open Five Slope Slope.Axis

variable {B : Data} (F : Axis B)

theorem unit_bound (hd : B.d < B.u + B.v) :
    F.t ≤ F.K * (1 - F.h * F.t) := by
  have h₀ := F.pos
  have h₁ := sub_pos.mpr B.vd
  have h₂ := B.vpos
  unfold t K h
  field_simp
  linarith only [hd]

theorem mass : F.β ≤ F.t * F.ν := by
  unfold β ν
  have h₀ := F.tp
  have h₁ := F.hp
  have h₂ := pos_p (B := B) 1
  have h₃ := pos_p (B := B) 2
  have h₄ := pos_p (B := B) 3
  linarith only [show 0 ≤ F.t^2*(p (B := B) 1+p (B := B) 2+
    F.h*F.t*p (B := B) 3) by positivity]

theorem cubic (hd : B.d < B.u + B.v) :
    (1 + F.K * F.h) * F.D (-F.h) ≤ 1 + (F.K - F.ν) * F.h := by
  have hν : 0 ≤ F.ν := by
    have h₀ := F.tp
    have h₁ := pos_p (B := B) 1
    have h₂ := pos_p (B := B) 2
    have h₃ := pos_p (B := B) 3
    unfold ν
    positivity
  have hh := (mass F).trans (mul_le_mul_of_nonneg_right (unit_bound F hd) hν)
  have hm := mul_le_mul_of_nonneg_left (mass F)
    (mul_pos (F.np.trans F.nK) F.hp).le
  have hu : (1+F.K*F.h)*F.β ≤ F.K*F.ν := by linarith only [hh,hm]
  unfold D
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg F.h)]

end
end SPR.N8.Head11
