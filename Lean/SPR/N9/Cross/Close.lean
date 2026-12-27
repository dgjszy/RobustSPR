import SPR.N9.Cross.Join
import SPR.N9.Anchor.Close

/-!
# The four internal pairs 22 33 55 66
-/

namespace SPR.N9.Cross

noncomputable section

open Normal

/-- Four pairs in regions 2,3,5,6 are impossible, with any two additional pins. -/
theorem impossible (L : Frame) : False := L.exclude

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.twice 2 && d.twice 3 && d.twice 5 && d.twice 6
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,h₂⟩,h₃⟩,h₅⟩,h₆⟩ := h
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice h₂
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h₃
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h₅
    obtain ⟨⟨m⟩,⟨p⟩⟩ := R.twice h₆
    exact impossible ⟨_,raw_valid R hz ht,rawPin ht a,rawPin ht c,rawPin ht u,rawPin ht v,
      rawPin ht x,rawPin ht y,rawPin ht m,rawPin ht p⟩

def exclusion : Exclusion := Anchor.exclusion.merge direct

set_option maxHeartbeats 11000000 in
-- Complete five - chart count after the regular eight - contact obstruction.
theorem count : exclusion.remaining.length = 43 := by decide +kernel
end
end SPR.N9.Cross

