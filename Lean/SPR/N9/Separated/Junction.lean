import SPR.N9.Separated.Sides

/-!
# The high side and its corner at infinity

After division by the fourth numerator coefficient the sole remaining
parameter is the ratio of the cubic and quartic coefficients.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

private theorem first (a b c w : ℝ) :
    (a * (1 - unit (w^2))^2 - b * unit (w^2) * (1 - unit (w^2)) + c * unit (w^2)^2)*
      (1 + w^2)^2 = a - b * w^2 + c * (w^2)^2 := by
  have h : 0 < 1 + w^2 := by positivity
  unfold unit
  field_simp
  ring

private theorem even_right (v : Vec) (w : ℝ) :
    evenSurface v 1 (unit (w^2)) * (1 + w^2)^2 = v 4 - v 6 * w^2 + v 8 * (w^2)^2 := by
  unfold evenSurface
  linear_combination first (v 4) (v 6) (v 8) w

private theorem odd_right (v : Vec) (w : ℝ) :
    oddSurface v 1 (unit (w^2)) * (1 + w^2)^2 = v 5 - v 7 * w^2 + v 9 * (w^2)^2 := by
  unfold oddSurface
  linear_combination first (v 5) (v 7) (v 9) w

private theorem weighted_right (v : Vec) (w : ℝ) :
    weightedOdd v 1 (unit (w^2)) * (1 + w^2)^3 =
      -v 3 + w^2 * (v 5 - v 7 * w^2 + v 9 * (w^2)^2) := by
  have h : 0 < 1 + w^2 := by positivity
  unfold weightedOdd unit
  field_simp
  ring

private theorem numerator_even (c : ℝ[X]) (hd : d.natDegree = 5) (h₀ : d.coeff 0 = 1)
    (w : ℝ) : evenSurface (profile c d) 1 (unit (w^2)) * (1 + w^2)^2 =
      c.coeff 4 * (evenAxis d).eval (w^2) := by
  rw [even_right, (local_axes hd.le _).1, h₀]
  change c.coeff 4 - c.coeff 4 * d.coeff 2 * w^2 + c.coeff 4 * d.coeff 4 * (w^2)^2 = _
  ring

private theorem numerator_odd (c : ℝ[X]) (hd : d.natDegree = 5)
    (w : ℝ) : weightedOdd (profile c d) 1 (unit (w^2)) * (1 + w^2)^3 =
      -c.coeff 3 + w^2 * c.coeff 4 * (oddAxis d).eval (w^2) := by
  rw [weighted_right, (local_axes hd.le _).2]
  change -c.coeff 3 + w^2 * (c.coeff 4 * d.coeff 1 - c.coeff 4 * d.coeff 3 * w^2 +
    c.coeff 4 * d.coeff 5 * (w^2)^2) = _
  ring

theorem on_right (hc : 0 < c.coeff 4) (hd : d.natDegree = 5) (h₀ : d.coeff 0 = 1)
    (v : Vec) (w : ℝ) :
    surface (profile c d) v 1 (unit (w^2)) * (1 + w^2)^5 =
      c.coeff 4 * adjusted (polynomial (right v)) d (c.coeff 3 / c.coeff 4) w := by
  have he : (1 - unit (w^2)) * (1 + w^2) = 1 := by
    have h : 0 < 1 + w^2 := by positivity
    unfold unit
    field_simp
    ring
  have h₁ := numerator_even c hd h₀ w
  have h₂ := numerator_odd c hd w
  have h₃ := mul_div_cancel₀ (c.coeff 3) hc.ne'
  unfold adjusted
  rw [pairing_axes, (right_axes v _).1, (right_axes v _).2,
    ← even_right v w, ← odd_right v w, mul_sub, ← mul_assoc (c.coeff 4) (_ / _) _, h₃]
  rw [mul_add (c.coeff 4), ← mul_assoc (c.coeff 4), ← h₁]
  unfold surface
  linear_combination
    evenSurface (profile c d) 1 (unit (w^2)) * evenSurface v 1 (unit (w^2)) * (1 + w^2)^4 * he +
    oddSurface v 1 (unit (w^2)) * (1 + w^2)^2 * h₂

theorem at_top (v : Vec) (c d : ℝ[X]) :
    surface (profile c d) v 1 1 = c.coeff 4 * d.coeff 5 * v 9 := by
  unfold surface weightedOdd oddSurface
  rw [show profile c d 9 = c.coeff 4 * d.coeff 5 by rfl]
  ring

end
end SPR.N9.Separated
