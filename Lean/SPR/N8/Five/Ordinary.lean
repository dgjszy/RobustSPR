import SPR.N8.Five.Interp

/-!
# Using the linear and quadratic information of the true cubic width
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Interp

variable {B : Data} (I : Interp B)

/-- Monotonicity bounds the distance from the first odd contact to β. -/
theorem distance :
    (B.u - I.β) * ((B.y - B.v) + (B.x - B.v) + (B.v - B.u)) ≤ (B.y - B.v) * (B.x - B.v) := by
  have he := B.dw.mono B.upos.le B.uv.le
  rw [I.gap,I.gap,Layout.U,Layout.U,Layout.V,Layout.V] at he
  apply le_of_mul_le_mul_left _ (mul_pos I.wp (sub_pos.mpr B.uv))
  linear_combination he

/-- The coefficient of degree two, extracted by the central difference at zero. -/
theorem second :
    I.β + B.x + B.y ≤ I.ζ * (I.Ω + B.u + B.v) := by
  have he (t : ℝ) := (SPR.N7.eval_width_degree_three B.dd t).symm.trans (I.gap t)
  simp only [Layout.U,Layout.V] at he
  apply le_of_mul_le_mul_left _ I.wp
  linarith only [he 1,he (-1),he 0,B.dw.coeff 2]

theorem tight : B.u - I.β < B.x - B.v := by
  have ha := sub_pos.mpr B.vy
  apply lt_of_mul_lt_mul_right _ ha.le
  linarith only [I.distance,mul_pos (sub_pos.mpr I.bu)
    (add_pos (sub_pos.mpr B.vx) (sub_pos.mpr B.uv))]

theorem large : (B.y - B.v) + 2 * B.v * (1 - I.ζ) < I.ζ * (I.Ω - B.v) := by
  linarith only [I.tight,I.second,mul_nonneg B.upos.le (sub_nonneg.mpr I.z1)]

theorem span :
    (B.y - B.v) + (B.x - B.v) - (B.u - I.β) ≤ I.Ω - B.v := by
  linarith only [I.second,mul_le_of_le_one_left (add_pos (add_pos I.po B.upos) B.vpos).le I.z1]

end Interp

end
end SPR.N8.Five
