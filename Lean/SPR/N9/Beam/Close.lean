import SPR.N9.Beam.Direction

/-!
# Elimination of two regular negative words from one oriented proof
-/

namespace SPR.N9.Beam

noncomputable section


open Normal

def sector : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.twice 3 && d.twice 4 && d.twice 5 &&
    ((d.twice 1 && d.marked 6 false && d.marked 7 true) ||
      (d.twice 7 && d.marked 1 false && d.marked 2 true))
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,h₃⟩,h₄⟩,h₅⟩,hs⟩ := h
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h₃
    obtain ⟨⟨f⟩,⟨g⟩⟩ := R.twice h₄
    obtain ⟨⟨p⟩,⟨q⟩⟩ := R.twice h₅
    have hv := raw_valid R hz ht
    rcases hs with ⟨⟨h₁,h₆⟩,h₇⟩|⟨⟨h₇,h₁⟩,h₂⟩
    · obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice h₁
      obtain ⟨w⟩ := R.marked h₆
      obtain ⟨z⟩ := R.marked h₇
      exact impossible hv (rawPin ht a) (rawPin ht c)
        (rawPin ht u) (rawPin ht v) (rawPin ht f) (rawPin ht g)
        (rawPin ht p) (rawPin ht q) (rawPin ht w) (rawPin ht z)
    obtain ⟨⟨w⟩,⟨z⟩⟩ := R.twice h₇
    obtain ⟨a⟩ := R.marked h₁
    obtain ⟨c⟩ := R.marked h₂
    exact impossible hv.flip
      (Pin.reverse hv (by decide) (by decide) (rawPin ht z))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht w))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht q))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht p))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht g))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht f))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht v))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht u))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht c))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht a))

def exclusion : Exclusion := Narrow.exclusion.merge sector

set_option maxHeartbeats 12000000 in
-- All of the old tests are included in this calculation.
theorem count : exclusion.remaining.length = 30 := by decide +kernel

end
end SPR.N9.Beam

