import SPR.N8.Remaining
import SPR.N8.Source33.Evaluate

/-!
# From a physical grid to the common nine readings
-/

namespace SPR.N8.Source33

noncomputable section

open Polynomial General General.RadiusBound Five

open Data33 Grid33

variable {K : Box 8} {u : Shift.Run K} (T : Roots u) (g : u.Grid)


theorem valid (hc : pair u.cuts) : Valid (frame T g) := by
  have R := rows g hc
  exact ⟨order T g hc, ⟨zeroS T g hc R.z, zeroP T g hc R.a, zeroQ T g hc R.w,
    zeroQ T g hc R.v, zeroS T g hc R.x, zeroP T g hc R.y, zeroK T g hc R.p,
    zeroK T g hc R.q⟩, mul_pos (scale_pos hc) T.atMinus.1,
    mul_pos (scale_pos hc) T.atPlus.1, even T g, odd T g hc, spectra T g hc⟩

theorem first (h : u.cuts = (3, 6)) : First (frame T g) := by
  have hc : Grid33.pair u.cuts := .inl h
  have R := rows g hc
  obtain ⟨hz, he, hb⟩ := (T.head hc R).first h
  exact ⟨hz, he, hb, zeroP T g hc (R.b h)⟩

theorem second (h : u.cuts = (2, 6)) : Second (frame T g) := by
  have hc : Grid33.pair u.cuts := .inr h
  have R := rows g hc
  exact ⟨(T.head hc R).second h, zeroK T g hc (R.B h)⟩

/-- Both implications refer to the same frame. The two branch conditions
include the actual equation at b and preserve the permitted zero endpoint. -/
theorem necessary (hc : Grid33.pair u.cuts) (hb : u.BoundaryBranch) :
    ∃ B : Frame, Valid B ∧ (u.cuts = (3, 6) → First B) ∧ (u.cuts = (2, 6) → Second B) := by
  obtain ⟨T⟩ := roots hc
  obtain ⟨g⟩ := hb.physical (ends hc).2
  exact ⟨_, valid T g hc, first T g, second T g⟩

end
end SPR.N8.Source33
