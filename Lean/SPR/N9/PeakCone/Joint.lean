import SPR.N9.PeakCone.Base

/-!
# True first-root cost and interpolation of the remaining budget
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
variable {a e l : ℝ}

theorem charge (ha : 1 ≤ a) (hb : a < 2) (he : 3/4 ≤ e) (hu : e < 3)
    (hl : 2 ≤ l) : 0 ≤ cost a e l := by
  rcases lt_or_ge e 2 with h | h
  · exact Test.sound (j := .last) (by decide +kernel)
      (show Range.Has ⟨1,2,1⟩ a by peak_range)
      (show Range.Has ⟨3,8,4⟩ e by peak_range)
      (show Range.Has ⟨2,0,1⟩ l by peak_range)
  · exact Test.sound (j := .last) (by decide +kernel)
      (show Range.Has ⟨1,2,1⟩ a by peak_range)
      (show Range.Has ⟨8,12,4⟩ e by peak_range)
      (show Range.Has ⟨2,0,1⟩ l by peak_range)

theorem joint (ha : 1 ≤ a) (hb : a < 10/7) (he : 3/4 ≤ e) (hu : e < 3)
    (hs : e < 1 → a < 5/4) : 0 ≤ mix a e ∧ 0 ≤ alone a e := by
  rcases lt_or_ge e 1 with h | h
  · have h' := hs h
    constructor
    · exact Test.sound (j := .mixed) (by decide +kernel)
        (show Range.Has ⟨4,5,4⟩ a by peak_range)
        (show Range.Has ⟨3,4,4⟩ e by peak_range)
        (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
    · exact Test.sound (j := .pure) (by decide +kernel)
        (show Range.Has ⟨4,5,4⟩ a by peak_range)
        (show Range.Has ⟨3,4,4⟩ e by peak_range)
        (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  constructor
  · exact Test.sound (j := .mixed) (by decide +kernel)
      (show Range.Has ⟨7,10,7⟩ a by peak_range)
      (show Range.Has ⟨1,3,1⟩ e by peak_range)
      (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  · exact Test.sound (j := .pure) (by decide +kernel)
      (show Range.Has ⟨7,10,7⟩ a by peak_range)
      (show Range.Has ⟨1,3,1⟩ e by peak_range)
      (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
end
end SPR.N9.PeakCone
