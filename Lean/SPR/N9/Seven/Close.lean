import SPR.N9.Seven.Source
import SPR.N9.Cross.Close

/-!
# Four double zeros and three early contacts on a regular nonic chart
-/

namespace SPR.N9.Seven

noncomputable section

open Normal

/-- No restrictions on the remaining three contacts are required. -/
theorem impossible (L : Frame) : False := L.exclude

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 0 true && d.twice 1 &&
    d.marked 2 false && d.twice 4 && d.marked 8 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,h₀⟩,h₁⟩,h₂⟩,h₄⟩,h₈⟩ := h
    obtain ⟨t⟩ := R.marked h₀
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice h₁
    obtain ⟨w⟩ := R.marked h₂
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h₄
    obtain ⟨p⟩ := R.marked h₈
    exact impossible ⟨_,raw_valid R hz ht,rawPin ht t,rawPin ht a,rawPin ht c,rawPin ht w,
      rawPin ht x,rawPin ht y,rawPin ht p⟩

def exclusion : Exclusion := Cross.exclusion.merge direct

set_option maxHeartbeats 11000000 in
-- Count all five charts with endpoint flags and signs fixed by the realization.
theorem count : exclusion.remaining.length = 41 := by decide +kernel

end
end SPR.N9.Seven

