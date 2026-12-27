import SPR.N9.Separated.Square
import SPR.N9.Separated.Rows

/-!
# A polynomial on the product of the compact frequency intervals

The factor t in the odd product is assigned to the numerator. Its low
coefficients and the first positive power on the high side then admit a
common continuous limit.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

def evenSurface (v : Vec) (x y : ℝ) :=
  (v 0 * (1 - x)^2 - v 2 * x * (1 - x)) * (1 - y)^2 +
    x^2 * (v 4 * (1 - y)^2 - v 6 * y * (1 - y) + v 8 * y^2)

def oddSurface (v : Vec) (x y : ℝ) :=
  (v 1 * (1 - x)^2 - v 3 * x * (1 - x)) * (1 - y)^2 +
    x^2 * (v 5 * (1 - y)^2 - v 7 * y * (1 - y) + v 9 * y^2)

def weightedOdd (v : Vec) (x y : ℝ) :=
  (v 1 * x * (1 - x) - v 3 * x^2) * (1 - y)^3 +
    x^2 * y * (v 5 * (1 - y)^2 - v 7 * y * (1 - y) + v 9 * y^2)

/-- A compactification of the physical cleared pairing at two scales. -/
def surface (b v : Vec) (x y : ℝ) :=
  (1 - y) * evenSurface b x y * evenSurface v x y + weightedOdd b x y * oddSurface v x y

theorem continuous_surface (b : Vec) :
    Continuous fun p : Vec × ℝ × ℝ ↦ surface b p.1 p.2.1 p.2.2 := by
  unfold surface evenSurface oddSurface weightedOdd
  fun_prop

def numerator (h : ℝ) (b : Vec) : Vec :=
  ![b 0,b 1,b 2,b 3,b 4,h * b 5,h * b 6,h^2 * b 7,h^2 * b 8,h^3 * b 9]

private theorem even_physical (v : Vec) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    evenSurface v (unit t) (unit (h * t)) * ((1 + t)^2 * (1 + h * t)^2) = E (shrink h v) t := by
  have hv : 0 < 1 + h * t := by positivity
  have hu : 0 < 1 + t := by positivity
  simp only [evenSurface, unit, E, shrink, scale, Matrix.cons_val]
  field_simp
  ring

private theorem odd_physical (v : Vec) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    oddSurface v (unit t) (unit (h * t)) * ((1 + t)^2 * (1 + h * t)^2) = O (shrink h v) t := by
  have hv : 0 < 1 + h * t := by positivity
  have hu : 0 < 1 + t := by positivity
  simp only [oddSurface, unit, O, shrink, scale, Matrix.cons_val]
  field_simp
  ring

private theorem weighted_physical (b : Vec) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    weightedOdd b (unit t) (unit (h * t)) * ((1 + t)^2 * (1 + h * t)^3) =
      t * O (numerator h b) t := by
  have hv : 0 < 1 + h * t := by positivity
  have hu : 0 < 1 + t := by positivity
  simp only [weightedOdd, unit, O, numerator, Matrix.cons_val]
  field_simp
  ring

theorem physical (b v : Vec) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    pair (shrink h v) (numerator h b) t =
      surface b v (unit t) (unit (h * t)) * ((1 + t)^4 * (1 + h * t)^5) := by
  have hy : (1 - unit (h * t)) * (1 + h * t) = 1 := by
    have hp : 0 < 1 + h * t := by positivity
    unfold unit
    field_simp
    ring
  have e : E (numerator h b) t = E (shrink h b) t := by
    change b 0 - b 2 * t + b 4 * t^2 - h * b 6 * t^3 + h^2 * b 8 * t^4 =
      1 * b 0 - 1 * b 2 * t + 1 * b 4 * t^2 - h * b 6 * t^3 + h^2 * b 8 * t^4
    ring
  have p : (1 - unit (h * t)) * ((1 + t)^4 * (1 + h * t)^5) =
      ((1 + t)^2 * (1 + h * t)^2)^2 := by
    linear_combination (1 + t)^4 * (1 + h * t)^4 * hy
  rw [pair, e, ← even_physical b ht hh, ← even_physical v ht hh,
    ← weighted_physical b ht hh, ← odd_physical v ht hh]
  unfold surface
  linear_combination -evenSurface b (unit t) (unit (h * t)) *
    evenSurface v (unit t) (unit (h * t)) * p

end
end SPR.N9.Separated
