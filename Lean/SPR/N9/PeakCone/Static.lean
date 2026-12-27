import SPR.N9.PeakCone.Base

/-!
# The two finite endpoints for the cost of each even term
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
variable {a e l : ℝ}

theorem at_two {m : ℕ} (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (ha : 1 ≤ a) (he : 3/4 ≤ e) (hd : 0 < slope m e) : 0 ≤ gap m a e 2 := by
  rcases hm with rfl | rfl | rfl <;> norm_num [slope,N] at hd
  · simpa only [Test.read,N,Nat.cast_ofNat] using
      Test.sound (j := .fixed 2 2) (by decide +kernel)
        (show Range.Has ⟨1,0,1⟩ a by peak_range)
        (show Range.Has ⟨3,4,4⟩ e by peak_range)
        (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  · simpa only [Test.read,N,Nat.cast_ofNat] using
      Test.sound (j := .fixed 3 2) (by decide +kernel)
        (show Range.Has ⟨1,0,1⟩ a by peak_range)
        (show Range.Has ⟨3,8,4⟩ e by peak_range)
        (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  rcases lt_or_ge e (21/16) with h | h
  · simpa only [Test.read,N,Nat.cast_ofNat] using
      Test.sound (j := .fixed 4 2) (by decide +kernel)
        (show Range.Has ⟨1,0,1⟩ a by peak_range)
        (show Range.Has ⟨12,21,16⟩ e by peak_range)
        (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  rcases lt_or_ge e (15/8) with g | g
  · simpa only [Test.read,N,Nat.cast_ofNat] using
      Test.sound (j := .fixed 4 2) (by decide +kernel)
        (show Range.Has ⟨1,0,1⟩ a by peak_range)
        (show Range.Has ⟨21,30,16⟩ e by peak_range)
        (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  · simpa only [Test.read,N,Nat.cast_ofNat] using
      Test.sound (j := .fixed 4 2) (by decide +kernel)
        (show Range.Has ⟨1,0,1⟩ a by peak_range)
        (show Range.Has ⟨30,48,16⟩ e by peak_range)
        (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])

theorem mid_ten (ha : 1 ≤ a) (he : 3/4 ≤ e) (hu : e < 2) :
    0 ≤ gap 3 a e 10 := by
  rcases lt_or_ge e (11/8) with h | h
  · simpa only [Test.read,N,Nat.cast_ofNat] using
      Test.sound (j := .fixed 3 10) (by decide +kernel)
        (show Range.Has ⟨1,0,1⟩ a by peak_range)
        (show Range.Has ⟨6,11,8⟩ e by peak_range)
        (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  · simpa only [Test.read,N,Nat.cast_ofNat] using
      Test.sound (j := .fixed 3 10) (by decide +kernel)
        (show Range.Has ⟨1,0,1⟩ a by peak_range)
        (show Range.Has ⟨11,16,8⟩ e by peak_range)
        (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])

theorem high_ten (ha : 10/7 ≤ a) (he : 3/4 ≤ e) (hu : e < 3) :
    0 ≤ gap 4 a e 10 := by
  rcases lt_or_ge e (21/16) with h | h
  · simpa only [Test.read,N,Nat.cast_ofNat] using
      Test.sound (j := .fixed 4 10) (by decide +kernel)
        (show Range.Has ⟨10,0,7⟩ a by peak_range)
        (show Range.Has ⟨12,21,16⟩ e by peak_range)
        (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  rcases lt_or_ge e (15/8) with g | g
  · simpa only [Test.read,N,Nat.cast_ofNat] using
      Test.sound (j := .fixed 4 10) (by decide +kernel)
        (show Range.Has ⟨10,0,7⟩ a by peak_range)
        (show Range.Has ⟨21,30,16⟩ e by peak_range)
        (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])
  · simpa only [Test.read,N,Nat.cast_ofNat] using
      Test.sound (j := .fixed 4 10) (by decide +kernel)
        (show Range.Has ⟨10,0,7⟩ a by peak_range)
        (show Range.Has ⟨30,48,16⟩ e by peak_range)
        (show Range.Has ⟨0,0,1⟩ 0 by norm_num [Range.Has])

end
end SPR.N9.PeakCone
