import SPR.N8.Radius.Small

/-!
# Eliminating the last true odd root using two distinct weak roots
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

/-- Readings at the two late weak even roots and the first true odd root. -/
structure Payments (F : Frame) (g n : ℝ) : Prop where
  gp : 0 < g
  small : Small F
  atH : g * (F.j-F.h) * (n-F.h) ≤ F.h^3
  atL : g * (F.l-F.j) * (F.l-n) ≤ F.l^3
  width : 27 * F.δ * F.E.coeff 0 ≤ 4 * F.y^3 * (g+3*F.y)

variable {P} {g n : ℝ} (D : Payments P.toFrame g n)

include D

theorem scaleBound :
    g / P.t ≤ (P.h ^ 3 / (P.j - P.h) + P.l ^ 3 / (P.l - P.j)) / (P.t * (P.l - P.h)) := by
  have hh := (le_div_iff₀ (sub_pos.mpr P.hj)).mpr (by
    linarith only [D.atH] : g*(n-P.h)*(P.j-P.h) ≤ P.h^3)
  have hl := (le_div_iff₀ (sub_pos.mpr P.jl)).mpr (by
    linarith only [D.atL] : g*(P.l-n)*(P.l-P.j) ≤ P.l^3)
  rw [div_le_div_iff₀ P.pos (mul_pos P.pos (sub_pos.mpr P.hl))]
  linarith only [mul_le_mul_of_nonneg_right (add_le_add hh hl) P.pos.le]

end
end SPR.N8.Radius
