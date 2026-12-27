import SPR.N9.PeakCone.Form

/-!
# Low strip and the probe at infinity
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

macro "peak_range" : tactic => `(tactic| (norm_num [Range.Has] <;> (try apply And.intro) <;> linarith))

/-- One full ray in A and the low-e strip. -/
theorem small {m : ℕ} {a e : ℝ} (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (ha : 1 ≤ a) (he : 0 ≤ e) (hu : e < 3/4) :
    0 ≤ gap m a e 0 ∧ 0 ≤ limit m a e := by
  have hA : Range.Has ⟨1,0,1⟩ a := by norm_num [Range.Has]; exact ha
  have hE : Range.Has ⟨0,3,4⟩ e := by peak_range
  have hL : Range.Has ⟨0,0,1⟩ 0 := by norm_num [Range.Has]
  rcases hm with rfl | rfl | rfl
  · constructor
    · simpa only [Test.read,N,Nat.cast_zero] using
        Test.sound (j := .fixed 2 0) (by decide +kernel) hA hE hL
    · exact Test.sound (j := .infinity 2) (by decide +kernel) hA hE hL
  · constructor
    · simpa only [Test.read,N,Nat.cast_zero] using
        Test.sound (j := .fixed 3 0) (by decide +kernel) hA hE hL
    · exact Test.sound (j := .infinity 3) (by decide +kernel) hA hE hL
  · constructor
    · simpa only [Test.read,N,Nat.cast_zero] using
        Test.sound (j := .fixed 4 0) (by decide +kernel) hA hE hL
    · exact Test.sound (j := .infinity 4) (by decide +kernel) hA hE hL

end
end SPR.N9.PeakCone
