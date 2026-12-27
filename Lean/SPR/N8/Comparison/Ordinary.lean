import SPR.N8.Comparison.Masses

/-!
# Clearing the common denominator in five charts
-/

namespace SPR.N8.Comparison

noncomputable section

open Gram Panels Envelope

namespace Valid

variable {d : Data ℝ} (h : Valid d)
include h

def scale (d : Data ℝ) := d.s * d.M * d.F * d.H * d.U * d.t * d.T

variable (v : (normal d).Feasible)
include v

theorem scale_pos : 0 < scale d :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h.s h.M)
    (h.F v)) h.H) h.U) h.t) (h.T v)

theorem first : d.first = (normal d).lhs * scale d := by
  rw [Shape.lhs, h.R v, h.sumD, h.pole]
  dsimp only [model, normal, scale, Data.first]
  field_simp [h.H.ne', h.M.ne', h.s.ne', h.U.ne', (h.F v).ne', (h.T v).ne']

theorem second : d.usual.J = (normal d).rhs * scale d := by
  rw [Shape.rhs, h.S v, h.pole]
  dsimp only [model, normal, scale, Data.usual]
  rw [show d.L - d.D = d.t by unfold Data.L; ring]
  field_simp [h.H.ne', h.M.ne', h.s.ne', h.U.ne', (h.F v).ne', h.t.ne']

omit v in
theorem third : d.usual.K = (normal d).last * scale d := by
  rw [Shape.last, h.sumL, normal, h.rate]
  dsimp only [scale, Data.usual]
  field_simp [h.M.ne', h.H.ne']

/-- Contradiction between the physical strict comparison and the closed
bound from (257), including equality in the latter. -/
theorem usual (r : d.usual.Good) : False :=
  (h.regular _).excludes v (h.scale_pos v) (h.first v) (h.second v) h.third r

omit v in
theorem cheap :
    d.s * d.y * d.m * d.F * d.G * (d.U + d.L) * d.T =
      Regular.cheap (normal d) * scale d := by
  rw [Regular.cheap, h.pole]
  dsimp only [normal, model, scale, Data.M]
  rw [show d.L - d.D = d.t by unfold Data.L; ring]
  field_simp [h.H.ne', h.n.ne', h.U.ne', h.t.ne']

omit v in
theorem extra :
    d.s * d.j * d.F * (d.F + 2 * d.G) * d.U * d.t * d.T =
      (normal d).C / (normal d).D * ((normal d).L + 3 * (normal d).g) * scale d := by
  rw [h.pole, normal, h.rate]
  dsimp only [model, scale]
  field_simp [h.M.ne', h.H.ne']
  unfold Data.F
  ring

/-- The last chart uses the linear lower bound and does not move E. -/
theorem far (r : d.far.Good) : False := by
  have hv : Regular (normal d) := h.regular _
  have ht := mul_lt_mul_of_pos_right (hv.linear v) (h.scale_pos v)
  rw [add_mul, ← h.cheap, ← h.extra, ← h.first v] at ht
  have he := r.2.2
  simp only [Data.far, sub_zero, mul_zero, Real.sqrt_zero] at he
  linarith only [ht, he]

end Valid

end
end SPR.N8.Comparison
