import SPR.N9.Span.Gain
import SPR.N9.Span.Sum
import SPR.N9.Span.Convex

/-!
# Increasing cost shortens the two middle distances
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)


theorem terminal :
    (L.c-L.α)*(L.u-L.c)*(L.v-L.c)*(L.n-L.c) <
      (L.c-L.a)*(L.c-L.b)^2*(L.x-L.c) := by
  have he := (sub_lt_sub_right L.nζ L.c).trans L.last_cost
  rw [L.explicit_cost,lt_div_iff₀ (mul_pos (mul_pos (sub_pos.mpr L.αc)
    (sub_pos.mpr L.cu)) (sub_pos.mpr L.cv)),mul_comm] at he
  exact he

theorem terminal_short :
    (L.n-L.c)*((L.u-L.c)*(L.v-L.c)) < (L.c-L.a)*(L.c-L.b)*(L.x-L.c) := by
  have he := L.terminal
  have h₁ := sub_pos.mpr L.cu
  have h₂ := sub_pos.mpr L.cv
  have h₃ := sub_pos.mpr (L.cx.trans L.xn)
  have h₄ := sub_pos.mpr L.bc
  apply (mul_lt_mul_iff_right₀ h₄).mp
  linarith only [he,mul_pos (sub_pos.mpr L.αb) (mul_pos (mul_pos h₁ h₂) h₃)]

theorem shorter : (L.u-L.c) + (L.v-L.c) < L.x-L.c := by
  apply sum_lt (sub_pos.mpr L.ac) (sub_pos.mpr L.bc) (sub_pos.mpr L.cu)
    (sub_lt_sub_right L.uv _) (sub_lt_sub_right L.vk _)
    (sub_lt_sub_right L.kx _) (sub_lt_sub_right L.xn _) L.terminal_short
  simp only [sub_add_sub_cancel,sub_sub_sub_cancel_right]
  exact L.width_floor

end
end SPR.N9.Span.Layout

