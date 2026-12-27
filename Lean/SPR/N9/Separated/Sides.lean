import SPR.N9.Separated.Surface

/-!
# Exact restrictions to the two limiting sides

The shared coefficients become the constant and linear terms on the
high side. In particular the same cubic numerator coefficient is used
on both sides of the junction.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

def profile (c d : ℝ[X]) : Vec :=
  ![c.coeff 0,c.coeff 1,c.coeff 2,c.coeff 3,c.coeff 4,
    c.coeff 4 * d.coeff 1,c.coeff 4 * d.coeff 2,c.coeff 4 * d.coeff 3,
    c.coeff 4 * d.coeff 4,c.coeff 4 * d.coeff 5]

/-- Signed axes in a local block of six source coefficients. -/
theorem block_axes (u : Fin 6 → ℝ) (t : ℝ) :
    (evenAxis (polynomial u)).eval t = u 0 - u 2 * t + u 4 * t^2 ∧
    (oddAxis (polynomial u)).eval t = u 1 - u 3 * t + u 5 * t^2 := by
  convert local_axes (polynomial_degree_le u) t using 2
  all_goals
    have h₀ : (polynomial u).coeff 0 = u 0 := polynomial_coeff u 0
    have h₁ : (polynomial u).coeff 1 = u 1 := polynomial_coeff u 1
    have h₂ : (polynomial u).coeff 2 = u 2 := polynomial_coeff u 2
    have h₃ : (polynomial u).coeff 3 = u 3 := polynomial_coeff u 3
    have h₄ : (polynomial u).coeff 4 = u 4 := polynomial_coeff u 4
    have h₅ : (polynomial u).coeff 5 = u 5 := polynomial_coeff u 5
    simp only [h₀, h₁, h₂, h₃, h₄, h₅]

theorem left_axes (v : Vec) (t : ℝ) :
    (evenAxis (polynomial (left v))).eval t = v 0 - v 2 * t + v 4 * t^2 ∧
    (oddAxis (polynomial (left v))).eval t = v 1 - v 3 * t + v 5 * t^2 :=
  block_axes (left v) t

theorem right_axes (v : Vec) (t : ℝ) :
    (evenAxis (polynomial (right v))).eval t = v 4 - v 6 * t + v 8 * t^2 ∧
    (oddAxis (polynomial (right v))).eval t = v 5 - v 7 * t + v 9 * t^2 :=
  block_axes (right v) t

private theorem compactify (a b c w : ℝ) :
    (a * (1 - unit (w^2))^2 - b * unit (w^2) * (1 - unit (w^2)) + c * unit (w^2)^2)*
      (1 + w^2)^2 = a - b * w^2 + c * (w^2)^2 := by
  have h : 0 < 1 + w^2 := by positivity
  unfold unit
  field_simp
  ring

private theorem even_left (v : Vec) (w : ℝ) :
    evenSurface v (unit (w^2)) 0 * (1 + w^2)^2 = v 0 - v 2 * w^2 + v 4 * (w^2)^2 := by
  unfold evenSurface
  linear_combination compactify (v 0) (v 2) (v 4) w

private theorem odd_left (v : Vec) (w : ℝ) :
    oddSurface v (unit (w^2)) 0 * (1 + w^2)^2 = v 1 - v 3 * w^2 + v 5 * (w^2)^2 := by
  unfold oddSurface
  linear_combination compactify (v 1) (v 3) (v 5) w

private theorem weighted_left (v : Vec) (w : ℝ) :
    weightedOdd v (unit (w^2)) 0 * (1 + w^2)^2 = w^2 * (v 1 - v 3 * w^2) := by
  have h : 0 < 1 + w^2 := by positivity
  unfold weightedOdd unit
  field_simp
  ring

theorem on_left (hc : c.natDegree ≤ 4) (d : ℝ[X]) (v : Vec) (w : ℝ) :
    surface (profile c d) v (unit (w^2)) 0 * (1 + w^2)^4 =
      Segment.pairing (polynomial (left v)) c w := by
  let u := profile c d
  have he : evenSurface u (unit (w^2)) 0 * (1 + w^2)^2 =
      c.coeff 0 - c.coeff 2 * w^2 + c.coeff 4 * (w^2)^2 := even_left u w
  have ho : weightedOdd u (unit (w^2)) 0 * (1 + w^2)^2 =
      w^2 * (c.coeff 1 - c.coeff 3 * w^2) := weighted_left u w
  have h := local_axes (hc.trans (by decide : 4 ≤ 5)) (w^2)
  rw [pairing_axes, h.1, h.2, (left_axes v _).1, (left_axes v _).2,
    coeff_eq_zero_of_natDegree_lt (show c.natDegree < 5 by omega), zero_mul, add_zero,
    ← he, ← ho, ← even_left v w, ← odd_left v w]
  unfold surface
  unfold u
  ring

end
end SPR.N9.Separated
