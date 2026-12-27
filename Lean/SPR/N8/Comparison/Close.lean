import SPR.N8.Comparison.Mapping
import SPR.N8.Panels.Domains
import SPR.N8.Panels.CheckG

/-!
# The reciprocal 112344567 branch is impossible
-/

namespace SPR.N8.Comparison

noncomputable section

open Gram Panels Envelope

open Envelope.Scene.Valid Panel

/-- No scene obeys the crossing test at every admissible price. Equalities
at 1/3, 1, 9/4 and at the depth threshold all enter the chart on the right. -/
theorem exclude {S : Scene} (h : S.Valid) {t : ℝ} (ht : 0 < t)
    (hf : ∀ y, Offered S y → (S.shape t y).Feasible) : False := by
  have hz := h.zp
  have hd := h.dp
  have he : 2 + S.z = S.n + 1 := by unfold Scene.n; ring
  rcases lt_or_ge ((S.n + 1) * S.D) 1 with hl | hl
  · have hl' : (2 + S.z) * S.D < 1 := by rwa [he]
    rcases lt_or_ge S.z (1 / 3) with hs | hs
    · have vf := hf _ (h.thinPrice hs.le hl)
      rcases lt_or_ge S.D S.z with hm | hm
      · exact Layout.exclude h ht A verifiedA (leftA hz hd hs hm) (by simp) hl vf
      · exact Layout.exclude h ht B verifiedB (leftB hz hs hm hl') (by simp) hl vf
    rcases lt_or_ge S.z 1 with hm | hm
    · exact Layout.exclude h ht C verifiedC (middleC hz hd hs hm hl') (by simp) hl
        (hf _ h.base)
    · have hc : 1 ≤ S.c := hm.trans (le_add_of_nonneg_right hd.le)
      exact Layout.exclude h ht D verifiedD (middleD hz hd hm hl') (by simp) hl
        (hf _ (h.improved hl hc))
  · have hl' : 1 ≤ (2 + S.z) * S.D := by rwa [he]
    have vf := hf _ (h.direct hl)
    rcases lt_or_ge S.z 1 with hm | hm
    · exact Layout.exclude h ht E verifiedE (rightE hz hm hl') (fun _ => hm.le) trivial vf
    rcases lt_or_ge S.z (9 / 4) with hs | hs
    · exact Layout.exclude h ht F verifiedF (rightF hz hm hs hl') (by simp) trivial vf
    · exact Layout.exclude h ht G verifiedG (rightG hz hs hl') (by simp) trivial vf

/-- Direct elimination on the level of the physical frame. -/
theorem noReverse {B : Reverse567.Frame} {w : ℝ} (h : Reverse567.Reduced B w) : False := by
  obtain ⟨hs, ht, hf⟩ := Envelope.necessary h
  exact exclude hs ht hf

end
end SPR.N8.Comparison
