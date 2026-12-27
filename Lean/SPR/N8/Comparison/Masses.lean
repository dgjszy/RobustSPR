import SPR.N8.Comparison.Model

/-!
# The two masses in the ordinary polynomial row
-/

namespace SPR.N8.Comparison

noncomputable section

open Gram Panels Envelope

namespace Valid

variable {d : Data ℝ} (h : Valid d)
include h

variable (v : (normal d).Feasible)
include v

theorem G : 0 < d.G := by
  have hg := v.1
  rw [h.pole] at hg
  simpa using (lt_div_iff₀ h.H).mp hg

theorem F : 0 < d.F := add_pos (mul_pos h.L h.H) (h.G v)

theorem T : 0 < d.T := add_pos (mul_pos h.D h.H) (h.G v)

omit v in
theorem sumL : (normal d).L + (normal d).g = d.F / d.H := by
  rw [h.pole]
  change d.L + d.G / d.H = (d.L * d.H + d.G) / d.H
  rw [add_div, mul_div_cancel_right₀ _ h.H.ne']

omit v in
theorem sumD : (normal d).D + (normal d).g = d.T / d.H := by
  rw [h.pole]
  change d.D + d.G / d.H = (d.D * d.H + d.G) / d.H
  rw [add_div, mul_div_cancel_right₀ _ h.H.ne']

theorem R : (normal d).R = (d.H - d.s * d.b) * (d.f * d.M + d.s * d.Y * d.L) /
    (d.s * d.M * d.F) := by
  rw [Shape.R, h.sumL, h.pole, normal, h.slope]
  dsimp only [model]
  rw [div_div_eq_mul_div]
  field_simp [h.H.ne', h.f.ne', h.M.ne', h.s.ne', (h.F v).ne']
  unfold Data.G
  ring

theorem S : (normal d).S = (d.f + d.s * d.L) * (d.H * d.M - d.s * d.Y * d.b) /
    (d.s * d.M * d.F) := by
  rw [Shape.S, h.sumL, h.pole, normal, h.slope]
  dsimp only [model]
  rw [div_div_eq_mul_div]
  field_simp [h.H.ne', h.f.ne', h.M.ne', h.s.ne', (h.F v).ne']
  unfold Data.G
  ring

end Valid

end
end SPR.N8.Comparison
