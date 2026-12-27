import SPR.N8.Angle33.Split

/-!
# The upper angle secant for every pivot from π to i
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem first_decreases {u s t : ℝ} (p : Pivot B u) (hs : B.A < s) (h : s ≤ t) :
    B.first u t ≤ B.first u s := by
  have hu := H.pivot_pos p
  have ha := sub_pos.mpr hs
  have hi := sub_pos.mpr H.iA
  have he := sub_pos.mpr (p.upper.trans (H.iA.trans hs))
  have hg := H.gap_pos
  have hp := H.prod_pos
  have h₁ := H.Ap.trans hs
  have ht := h₁.trans_le h
  unfold Frame.first
  gcongr

theorem last_decreases {u s t : ℝ} (p : Pivot B u) (hu : B.π ≤ u)
    (hs : B.A < s) (h : s ≤ t) : B.last u t ≤ B.last u s := by
  have h₀ := H.above_A hs
  have ha := sub_pos.mpr hs
  have he := sub_pos.mpr (p.upper.trans (H.iA.trans hs))
  have hc := sub_pos.mpr (H.cs.trans h₀)
  have hx := sub_pos.mpr (H.xs.trans h₀)
  have hw := sub_pos.mpr (H.cross_i.trans H.iA)
  have hr := sub_pos.mpr (H.re.trans H.ex)
  have hp := sub_nonneg.mpr hu
  have hm := H.Mpos
  have ht := sub_pos.mpr ((p.upper.trans (H.iA.trans hs)).trans_le h)
  have hy := sub_pos.mpr ((H.xs.trans h₀).trans_le h)
  unfold Frame.last
  gcongr

theorem turn_le {u s t : ℝ} (p : Pivot B u) (hu : B.π ≤ u)
    (hs : B.A < s) (h : s ≤ t) : B.turn u t ≤ B.turn u s := by
  rw [H.split_turn p.upper hs, H.split_turn p.upper (hs.trans_le h)]
  exact add_le_add (H.first_decreases p hs h) (H.last_decreases p hu hs h)

end Valid

end
end SPR.N8.Data33
