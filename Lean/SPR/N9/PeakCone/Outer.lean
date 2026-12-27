import SPR.N9.PeakCone.Base

/-!
# Right probe beyond the last weak even root
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
variable {a e l : ℝ}

theorem outside {m : ℕ} (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (ha : 1 ≤ a) (hb : a < 2) (he : 3/4 ≤ e) (hu : e < 3) (hs : e < 1 → a < 5/4)
    (hl : 0 ≤ l) (ht : l < 1/10) : 0 ≤ future m a e l := by
  rcases lt_or_ge e 1 with h | h
  · have h' := hs h
    rcases hm with rfl | rfl | rfl
    · exact Test.sound (j := .shifted 2) (by decide +kernel)
        (show Range.Has ⟨4,5,4⟩ a by peak_range)
        (show Range.Has ⟨3,4,4⟩ e by peak_range)
        (show Range.Has ⟨0,1,10⟩ l by peak_range)
    · exact Test.sound (j := .shifted 3) (by decide +kernel)
        (show Range.Has ⟨4,5,4⟩ a by peak_range)
        (show Range.Has ⟨3,4,4⟩ e by peak_range)
        (show Range.Has ⟨0,1,10⟩ l by peak_range)
    · exact Test.sound (j := .shifted 4) (by decide +kernel)
        (show Range.Has ⟨4,5,4⟩ a by peak_range)
        (show Range.Has ⟨3,4,4⟩ e by peak_range)
        (show Range.Has ⟨0,1,10⟩ l by peak_range)
  rcases hm with rfl | rfl | rfl
  · exact Test.sound (j := .shifted 2) (by decide +kernel)
      (show Range.Has ⟨1,2,1⟩ a by peak_range)
      (show Range.Has ⟨1,3,1⟩ e by peak_range)
      (show Range.Has ⟨0,1,10⟩ l by peak_range)
  · exact Test.sound (j := .shifted 3) (by decide +kernel)
      (show Range.Has ⟨1,2,1⟩ a by peak_range)
      (show Range.Has ⟨1,3,1⟩ e by peak_range)
      (show Range.Has ⟨0,1,10⟩ l by peak_range)
  · exact Test.sound (j := .shifted 4) (by decide +kernel)
      (show Range.Has ⟨1,2,1⟩ a by peak_range)
      (show Range.Has ⟨1,3,1⟩ e by peak_range)
      (show Range.Has ⟨0,1,10⟩ l by peak_range)
end
end SPR.N9.PeakCone
