import SPR.N8.Comparison.BasePrice

/-!
# The positive scale on the reciprocal-price chart
-/

namespace SPR.N8.Comparison

noncomputable section

open Gram Panels Envelope

namespace BaseRow

variable {d : Data ℝ} (h : Valid d)
include h

def scale (d : Data ℝ) := d.s * F d * H d * d.U * d.c * A d * Y d

theorem scale_pos : 0 < scale d :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h.s
    (fp h)) (hp h)) h.U) h.c) (ap h)) (yp h)

theorem R : (basic d).R =
    (H d - d.s * d.z * Y d * d.t) * (M d + Q d * d.L) / (d.s * Y d * F d) := by
  rw [Shape.R, sumL h, slope h, pole h]
  dsimp only [basic, model]
  rw [div_div_eq_mul_div]
  field_simp [(mp h).ne', (hp h).ne', (yp h).ne', (fp h).ne', h.s.ne']
  unfold G M
  ring

theorem S : (basic d).S =
    (d.f + d.s * d.L) * (d.c + d.t) * A d / (d.s * F d) := by
  rw [Shape.S, sumL h, slope h, pole h]
  dsimp only [basic, model]
  have he : 1 - Q d / M d * (G d / H d) = (d.c + d.t) * A d / H d := by
    rw [← difference]
    unfold G
    field_simp [(mp h).ne', (hp h).ne']
  rw [he, div_div_eq_mul_div]
  field_simp [(hp h).ne', (fp h).ne', h.s.ne']

theorem first : d.base.I = (basic d).lhs * scale d := by
  change (H d - d.s * d.z * Y d * d.t) * (M d + Q d * d.L) * (d.U * H d - G d) * H d = _
  rw [Shape.lhs, R h, sumD h, pole h]
  dsimp only [basic, model, scale]
  field_simp [(hp h).ne', (yp h).ne', (fp h).ne', (ap h).ne', h.L.ne', h.c.ne',
    h.s.ne', h.U.ne']

theorem second : d.base.J = (basic d).rhs * scale d := by
  change (d.f + d.s * d.L) * (d.c + d.t) * (A d) ^ 2 * d.z * d.f * (Y d) ^ 2 *
    d.c * (d.U + d.L) = _
  rw [Shape.rhs, S h, pole h]
  dsimp only [basic, model, scale]
  rw [show d.L - d.D = d.t by unfold Data.L; ring]
  unfold G M
  field_simp [(hp h).ne', (fp h).ne', h.t.ne', h.s.ne', h.U.ne']

theorem third : d.base.K = (basic d).last * scale d := by
  change d.s * (F d) ^ 2 * d.k * d.n * d.U * d.c * A d = _
  rw [Shape.last, sumL h]
  dsimp only [basic, model, scale, Y]
  field_simp [(hp h).ne', h.D.ne', h.y.ne']

theorem excludes (v : (basic d).Feasible) (r : d.base.Good) : False :=
  (h.regular _).excludes v (scale_pos h) (first h) (second h) (third h) r

end BaseRow

end
end SPR.N8.Comparison
