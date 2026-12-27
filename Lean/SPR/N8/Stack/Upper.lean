import SPR.N8.Stack.Prices

/-!
# The same comparison at the weak upper endpoint
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

theorem odd_ratio {u : ℝ} (_hu : A.x < u) :
    oddProduct A.toLayout u = oddProduct A.toLayout A.x*
      (B.ψ u 0 * B.ψ u A.c * B.ψ u A.d * B.χ u A.j * B.ψ u A.ξ * B.ψ u A.β * B.χ u A.N) := by
  have h₀ := A.xp
  have h₁ := sub_pos.mpr (A.ca.trans (A.ab.trans A.bx))
  have h₂ := sub_pos.mpr A.dx
  have h₃ := sub_pos.mpr ((A.xy.trans A.yh).trans A.hj)
  have h₄ := sub_pos.mpr (A.ξb.trans A.bx)
  have h₅ := sub_pos.mpr (A.βv.trans A.vx)
  have h₆ := sub_pos.mpr (A.xy.trans A.yN)
  unfold oddProduct ψ χ
  simp only [sub_zero,← neg_sub A.x A.c,← neg_sub A.x A.d,← neg_sub A.x A.ξ,← neg_sub A.x A.β]
  field_simp
  ring

theorem at_h : B.rel A.h < B.price A.h := by
  obtain ⟨c,hc,hs,hx⟩ := B.tilt
  have hu := A.xy.trans A.yh
  have h₀ := B.ψpos hu A.xp
  have h₁ := B.ψpos hu (A.ca.trans (A.ab.trans A.bx))
  have h₂ := B.ψpos hu A.dx
  have h₃ := B.χpos hu A.hj
  have h₄ := B.ψpos hu (A.ξb.trans A.bx)
  have h₅ := B.ψpos hu (A.βv.trans A.vx)
  have h₆ := B.χpos hu A.hN
  have h₇ := B.ψle hu (A.ξb.trans A.bu).le (A.uv.trans A.vx)
  have h₈ := B.ψle hu A.βv.le A.vx
  rw [rel,hs,B.odd_ratio hu,div_lt_iff₀ A.px,← mul_assoc]
  refine (mul_lt_mul_of_pos_right hx
    (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h₀ h₁) h₂) h₃) h₄) h₅) h₆)).trans_le ?_
  rw [mul_comm (A.S.eval A.x),price]
  apply mul_le_mul_of_nonneg_right _ A.px.le
  apply mul_le_mul_of_nonneg_right _ h₆.le
  have hp := mul_pos (mul_pos (mul_pos h₀ h₁) h₂) h₃
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₇ hp.le) h₈ h₅.le
    (mul_pos hp (h₄.trans_le h₇)).le

end Model

end
end SPR.N8.Stack
