import SPR.N9.PeakCone.Base

/-!
# Upper bounds on the peak parameters from positive slopes
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
variable {a e l : ℝ}

theorem increasing {m : ℕ} (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (ha : 1 ≤ a) (he : 3/4 ≤ e) (hd : 0 < slope m e) : 0 ≤ rising m a e := by
  rcases hm with rfl | rfl | rfl <;> norm_num [slope,N] at hd
  · exact Test.sound (j := .improving 2) (by decide +kernel)
      (show Range.Has ⟨1,0,1⟩ a by peak_range)
      (show Range.Has ⟨3,4,4⟩ e by peak_range)
      (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  · exact Test.sound (j := .improving 3) (by decide +kernel)
      (show Range.Has ⟨1,0,1⟩ a by peak_range)
      (show Range.Has ⟨3,8,4⟩ e by peak_range)
      (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  · exact Test.sound (j := .improving 4) (by decide +kernel)
      (show Range.Has ⟨1,0,1⟩ a by peak_range)
      (show Range.Has ⟨3,12,4⟩ e by peak_range)
      (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])

theorem narrow {m : ℕ} (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (ha : 5/4 ≤ a) (he : 3/4 ≤ e) (hu : e < 1) : 0 ≤ limit m a e := by
  rcases hm with rfl | rfl | rfl
  · exact Test.sound (j := .infinity 2) (by decide +kernel)
      (show Range.Has ⟨5,0,4⟩ a by peak_range)
      (show Range.Has ⟨3,4,4⟩ e by peak_range)
      (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  · exact Test.sound (j := .infinity 3) (by decide +kernel)
      (show Range.Has ⟨5,0,4⟩ a by peak_range)
      (show Range.Has ⟨3,4,4⟩ e by peak_range)
      (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  · exact Test.sound (j := .infinity 4) (by decide +kernel)
      (show Range.Has ⟨5,0,4⟩ a by peak_range)
      (show Range.Has ⟨3,4,4⟩ e by peak_range)
      (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])

theorem large {m : ℕ} (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (ha : 2 ≤ a) (he : 3/4 ≤ e) (hd : 0 < slope m e) : 0 ≤ limit m a e := by
  rcases hm with rfl | rfl | rfl <;> norm_num [slope,N] at hd
  · exact Test.sound (j := .infinity 2) (by decide +kernel)
      (show Range.Has ⟨2,0,1⟩ a by peak_range)
      (show Range.Has ⟨3,4,4⟩ e by peak_range)
      (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  · exact Test.sound (j := .infinity 3) (by decide +kernel)
      (show Range.Has ⟨2,0,1⟩ a by peak_range)
      (show Range.Has ⟨3,8,4⟩ e by peak_range)
      (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  rcases lt_or_ge e (15/8) with h | h
  · exact Test.sound (j := .infinity 4) (by decide +kernel)
      (show Range.Has ⟨2,0,1⟩ a by peak_range)
      (show Range.Has ⟨6,15,8⟩ e by peak_range)
      (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  · exact Test.sound (j := .infinity 4) (by decide +kernel)
      (show Range.Has ⟨2,0,1⟩ a by peak_range)
      (show Range.Has ⟨15,24,8⟩ e by peak_range)
      (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
end
end SPR.N9.PeakCone
