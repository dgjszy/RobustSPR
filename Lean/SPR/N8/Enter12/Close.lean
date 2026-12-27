import SPR.N8.Enter12.Valid
import SPR.N8.Far12.Exclude
import SPR.N8.Source33.Necessary

/-!
# Eliminating 012334566 on the repeated boundary branch
-/

namespace SPR.N8.Data33

noncomputable section

open General

/-- All price bands are impossible for the data of the 012 word. -/
theorem Valid.noSecond {B : Frame} (H : Valid B) (h : Second B) : False :=
  (H.head_valid h).impossible

/-- The first physical contact of this word may lie at zero. -/
theorem no012 {K : Box 8} (u : Shift.Run K) (hb : u.BoundaryBranch)
    (hc : u.cuts = (2, 6)) : False := by
  obtain ⟨B, H, _, h⟩ := Source33.necessary (u := u) (.inr hc) hb
  exact H.noSecond (h hc)

end
end SPR.N8.Data33
