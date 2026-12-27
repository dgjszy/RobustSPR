import SPR.N9.Spaced.Frame
import SPR.N9.Spaced.Physical

/-!
# Early-origin displacement improves both terminal bounds
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


theorem estimates {B : Data} (h : Late B) (hq : B.L.p ≤ B.y ^ 2) :
    (7 * B.y < 5 * B.j ∧ 7 * B.y < 4 * B.p) ∧
    (-B.y ≤ B.L.m → 2 * B.y < B.j ∧ 33 * B.y < 13 * B.p) := by
  obtain ⟨ρ,hp,he,hh,hl⟩ := earlier h
  let F : Axis B := ⟨ρ,hp,he,hh,hl,h⟩
  have H := F.frame.estimates F.long (F.cap hq)
  change (7 * (B.y + ρ) < 5 * (B.j + ρ) ∧ 7 * (B.y + ρ) < 4 * (B.p + ρ)) ∧
    (-(B.y + ρ) ≤ B.L.m + ρ → 2 * (B.y + ρ) < B.j + ρ ∧ 33 * (B.y + ρ) < 13 * (B.p + ρ)) at H
  refine ⟨⟨by linarith only [hp,H.1.1],by linarith only [hp,H.1.2]⟩,fun hm ↦ ?_⟩
  obtain ⟨hj,hw⟩ := H.2 (by linarith only [hm,hp])
  exact ⟨by linarith only [hp,hj],by linarith only [hp,hw]⟩

end
end SPR.N9.Spaced

