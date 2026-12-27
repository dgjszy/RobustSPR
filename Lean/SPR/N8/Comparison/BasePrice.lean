import SPR.N8.Comparison.Model

/-!
# The two cancellations at the reciprocal price
-/

namespace SPR.N8.Comparison

noncomputable section

open Gram Panels Envelope

namespace BaseRow

variable {d : Data ℝ} (h : Valid d)
include h

def Y (d : Data ℝ) := d.n * d.y
def M (d : Data ℝ) := d.f * Y d
def Q (d : Data ℝ) := d.s * (d.z * d.y + d.n * d.D * d.k)
def A (d : Data ℝ) := M d + Q d * d.D
def H (d : Data ℝ) := M d * (d.c + d.t) + Q d * d.c * d.L
def G (d : Data ℝ) := d.z * M d * d.t
def F (d : Data ℝ) := d.L * H d + G d

theorem yp : 0 < Y d := mul_pos h.n h.y
theorem mp : 0 < M d := mul_pos h.f (yp h)
theorem qp : 0 < Q d :=
  mul_pos h.s (add_pos (mul_pos h.z h.y) (mul_pos (mul_pos h.n h.D) h.k))
theorem ap : 0 < A d := add_pos (mp h) (mul_pos (qp h) h.D)
theorem hp : 0 < H d :=
  add_pos (mul_pos (mp h) (add_pos h.c h.t)) (mul_pos (mul_pos (qp h) h.c) h.L)
theorem fp : 0 < F d := add_pos (mul_pos h.L (hp h)) (mul_pos (mul_pos h.z (mp h)) h.t)

theorem slope : (basic d).ν = Q d / M d := by
  rw [basic, h.slope]
  unfold Data.Y Data.M Q M Y
  field_simp [h.m.ne']

theorem pole : (basic d).g = G d / H d := by
  rw [Shape.g, slope h]
  dsimp only [basic, model]
  rw [show d.z + d.L = d.c + d.t by unfold Data.c Data.L; ring]
  have he : 1 / d.c * (d.c + d.t) + Q d / M d * d.L = H d / (M d * d.c) := by
    unfold H
    field_simp [(mp h).ne', h.c.ne']
  rw [he, div_div_eq_mul_div]
  unfold G
  field_simp [(hp h).ne', h.c.ne']
  ring

theorem sumL : (basic d).L + (basic d).g = F d / H d := by
  rw [pole h]
  change d.L + G d / H d = (d.L * H d + G d) / H d
  rw [add_div, mul_div_cancel_right₀ _ (hp h).ne']

/-- D H + G contains the full factor c L A. -/
theorem sumD : (basic d).D + (basic d).g = d.c * d.L * A d / H d := by
  rw [pole h]
  change d.D + G d / H d = _
  have he : d.D * H d + G d = d.c * d.L * A d := by
    unfold H G A Data.c Data.L
    ring
  rw [← he, add_div, mul_div_cancel_right₀ _ (hp h).ne']

omit h in
theorem difference (d : Data ℝ) : H d - d.z * Q d * d.t = (d.c + d.t) * A d := by
  unfold H A Data.c Data.L
  ring

end BaseRow

end
end SPR.N8.Comparison
