import SPR.N8.Raw11.Tilt
import SPR.N8.ShiftLong11.Exclude
import SPR.N8.Source33.Necessary

/-!
# Eliminating 011334566 on the repeated boundary branch
-/

namespace SPR.N8.Data33

noncomputable section

open General

/-- Failure in the first word would give a reversed pair in ξ coordinates. -/
theorem Valid.noFirst {B : Frame} (H : Valid B) (h : First B) : False := by
  obtain ⟨D⟩ := H.tilt_data h
  exact D.impossible

/-- The final cut pair is impossible, including the zero first contact. -/
theorem no011 {K : Box 8} (u : Shift.Run K) (hb : u.BoundaryBranch)
    (hc : u.cuts = (3, 6)) : False := by
  obtain ⟨B, H, h, _⟩ := Source33.necessary (u := u) (.inl hc) hb
  exact H.noFirst (h hc)

end
end SPR.N8.Data33
