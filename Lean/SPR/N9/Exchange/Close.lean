import SPR.N9.Exchange.First
import SPR.N9.Exchange.Last
import SPR.N9.Words.Stage

/-!
# Removal of all upper four-contact exchange patterns

The first and last cell pairs are read directly, with the proper
ordinary width on each side.
-/

namespace SPR.N9.Exchange

/-- The three double cells need not be consecutive in the word. -/
def exclusion : Exclusion where
  test d := d.twice 2 && d.twice 6 && (d.twice 1 || d.twice 7)
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h
    obtain ⟨⟨hu,hw⟩,he⟩ := h
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨w⟩,⟨z⟩⟩ := R.twice hw
    rcases he with hh | hh
    · obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hh
      exact no_first x y u v w z
    · obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hh
      have ht : d.hit true 3 true := (Bool.and_eq_true_iff.mp hh).2
      exact no_last u v w z x y (R.high_hit ht)

set_option maxHeartbeats 4000000 in
-- Reduce the complete initial table followed by this Boolean test.
theorem count : exclusion.remaining.length = 182 := by decide +kernel

end SPR.N9.Exchange

