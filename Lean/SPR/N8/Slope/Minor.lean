import SPR.N8.Slope.Scalar

/-!
# Two estimates when the effective first slope is small

At the first node one square remainder can be used throughout the whole
range of the slope. This removes the three subcases in the contact notes.
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

variable {h t w s e : ℝ}

theorem minor_first (hh : 0 < h) (ht : 0 < t) (hw : 0 < w) (he : 0 ≤ e)
    (hc : 0 < 1 - (t + e) * h) (hg : 0 < s - t + w) :
    (1 - (t + e) * h) * (1 - (s - e) * h + support t w (s - e) * h ^ 2) ≤
      (1 - t * h) * (1 - s * h / 2) ^ 2 := by
  let g := s-t+w
  have hp : 0 < g := hg
  calc
    _ ≤ (1-(t+e)*h)*(1-(s-e)*h+support t w (s-e)*h^2) +
        h^2*((1-(t+e)*h)*(g*(t+w)/2+(g/2-e)^2)+h*e*(s/2-t-e)^2) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by unfold g support; ring

theorem minor_last (ht : 0 < t) (hw : 0 < w) (hg : 0 < s - t + w) (e : ℝ) :
    (w + t + e) * price t w (s - e) ≤ (w + t) * (w + s / 2) ^ 2 := by
  let g := s-t+w
  have hp : 0 < g := hg
  calc
    _ ≤ (w+t+e)*price t w (s-e) +
        (w+t)*(g*(w+t)+(g-e/2)^2+3*e^2/4)/4 := le_add_of_nonneg_right (by positivity)
    _ = _ := by unfold g price; ring

/-- Clearing the first factor preserves a nonnegative error. -/
theorem minor_factor {T A C E : ℝ} (h : A * 2 - C = T - E)
    (ht : 0 < T) (ha : 0 ≤ (A - T) * E) (he : 0 < T + E) :
    T ^ 2 * C ≤ A ^ 2 * (T + E) := by
  have hc : C = 2*A-T+E := by linarith
  rw [hc]
  linarith only [mul_nonneg (sq_nonneg (A-T)) he.le,mul_nonneg ha ht.le]

end
end SPR.N8.Slope
