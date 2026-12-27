import SPR.N9.Hub.Both
import SPR.N9.Origin.Close

/-!
# The central five pairs on the regular chart
-/

namespace SPR.N9.Hub

open Normal

def middle : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.twice 2 && d.twice 3 &&
    d.twice 4 && d.twice 5 && d.twice 6
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hx⟩,hp⟩,hr⟩ := h
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    obtain ⟨⟨p⟩,⟨q⟩⟩ := R.twice hp
    obtain ⟨⟨r⟩,⟨s⟩⟩ := R.twice hr
    exact impossible (raw_valid R hz ht) (rawPin ht a) (rawPin ht c)
      (rawPin ht u) (rawPin ht v) (rawPin ht x) (rawPin ht y)
      (rawPin ht p) (rawPin ht q) (rawPin ht r) (rawPin ht s)

def exclusion : Exclusion := Origin.exclusion.merge middle

set_option maxHeartbeats 8000000 in
-- Include both single-end filters and both orientations of the regular test.
theorem count : exclusion.remaining.length = 86 := by decide +kernel

end SPR.N9.Hub

