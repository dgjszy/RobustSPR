import SPR.N8.Slope.Axis

/-!
# Position of the first double zero relative to the first odd pole
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open Five Slope Slope.Axis

variable {B : Data} (F : Axis B)

theorem pole (he : B.τ * B.y < B.c ^ 2) :
    0 < F.t * F.h + F.C * F.h - 2 * (F.A * F.h) := by
  have h₀ := F.pos
  have h₁ := B.vpos
  have h₂ := sub_pos.mpr B.cv
  have h₃ := sub_pos.mpr B.τv
  have hh : B.τ*(2*B.v-B.c) < B.c*B.v := by
    have ha : B.τ*B.v < B.c^2 := (mul_lt_mul_of_pos_left B.vy B.τp).trans he
    apply lt_of_mul_lt_mul_left _ h₁.le
    linarith only [mul_lt_mul_of_pos_right ha (add_pos h₁ h₂),
      mul_nonneg B.cpos.le (sq_nonneg (B.v-B.c))]
  unfold t Axis.C A h
  field_simp
  linarith only [mul_lt_mul_of_pos_right hh (sub_pos.mpr B.uv)]

end
end SPR.N8.Head11
