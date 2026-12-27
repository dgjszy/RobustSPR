import SPR.N8.Units33.Crossing

/-!
# Separating the upper angle into decreasing factors
-/

namespace SPR.N8.Data33

noncomputable section

namespace Frame

variable (B : Frame)

def turn (u t : ℝ) := t / (t - u) * (B.U t * B.phi t - 1)
def first (u t : ℝ) := (1 + u / (t - u)) * (B.A - B.i + B.gap + B.prod / t) / (t - B.A)
def last (u t : ℝ) := B.M * (1 + (B.A - B.cross) / (t - B.A)) * (1 + (B.ξ - B.ρ) / (t - B.ξ))*
    (1 + (u - B.π) / (t - u)) / (t - B.c)

end Frame

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem above_A {t : ℝ} (ht : B.A < t) : B.s < t := H.si.trans (H.iA.trans ht)

theorem split_first {u t : ℝ} (hu : u < B.i) (ht : B.A < t) :
    t / (t - u) * (B.phi t - 1) = B.first u t := by
  have hp := H.Ap.trans ht
  have ha := sub_pos.mpr ht
  have h := sub_pos.mpr (hu.trans (H.iA.trans ht))
  unfold Frame.phi Frame.first Frame.gap Frame.prod
  field_simp
  ring

theorem split_last {u t : ℝ} (hu : u < B.i) (ht : B.A < t) :
    t / (t - u) * (B.U t - 1) * B.phi t = B.last u t := by
  have hs := H.above_A ht
  have hp := H.Ap.trans ht
  have ha := sub_pos.mpr ht
  have h := sub_pos.mpr (hu.trans (H.iA.trans ht))
  have hx := sub_pos.mpr (H.xs.trans hs)
  have hc := sub_pos.mpr (H.cs.trans hs)
  rw [H.unit_cross hs, add_sub_cancel_left]
  unfold Frame.phi Frame.last
  field_simp
  ring

theorem split_turn {u t : ℝ} (hu : u < B.i) (ht : B.A < t) :
    B.turn u t = B.first u t + B.last u t := by
  rw [← H.split_first hu ht, ← H.split_last hu ht, Frame.turn]
  ring

end Valid

end
end SPR.N8.Data33
