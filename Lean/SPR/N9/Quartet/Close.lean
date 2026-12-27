import SPR.N9.Quartet.Extract
import SPR.N9.Quartet.Eliminate
import SPR.N9.Seven.Close
import SPR.N9.Normal.Reverse

/-!
# The two readings of the regular 03344568 configuration
-/

namespace SPR.N9.Quartet

noncomputable section


open Normal

/-- A physical eight-row obstruction is impossible without requiring
that the two leading coefficients of either axis coincide. -/
theorem impossible (L : Frame) (h : L.Active) : False := by
  letI := h
  obtain ⟨I⟩ := L.plot
  obtain ⟨P⟩ := I.bridge
  obtain ⟨K⟩ := P.remainder
  obtain ⟨F⟩ := K.shape
  obtain ⟨M⟩ := F.scalar
  exact M.impossible

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 0 true && d.twice 3 &&
    d.twice 4 && d.marked 5 false && d.marked 6 true && d.marked 8 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,h₀⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₈⟩ := h
    obtain ⟨t⟩ := R.marked h₀
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h₃
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h₄
    obtain ⟨m⟩ := R.marked h₅
    obtain ⟨p⟩ := R.marked h₆
    obtain ⟨w⟩ := R.marked h₈
    exact (choose (raw_valid R hz ht) (rawPin ht t) (rawPin ht u) (rawPin ht v)
      (rawPin ht x) (rawPin ht y) (rawPin ht m) (rawPin ht p) (rawPin ht w)).elim impossible

def reciprocal : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 8 false && d.twice 5 &&
    d.twice 4 && d.marked 3 true && d.marked 2 false && d.marked 0 true
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,h₈⟩,h₅⟩,h₄⟩,h₃⟩,h₂⟩,h₀⟩ := h
    have hv := raw_valid R hz ht
    obtain ⟨t⟩ := R.marked h₈
    obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice h₅
    obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice h₄
    obtain ⟨m⟩ := R.marked h₃
    obtain ⟨p⟩ := R.marked h₂
    obtain ⟨w⟩ := R.marked h₀
    exact (choose hv.flip
      (Pin.reverse hv (by decide) (by decide) (rawPin ht t))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht u))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht v))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht x))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht y))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht m))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht p))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht w))).elim impossible

def exclusion : Exclusion := (Seven.exclusion.merge direct).merge reciprocal

set_option maxHeartbeats 12000000 in
-- Count the two genuine readings separately.
theorem count : exclusion.remaining.length = 37 := by decide +kernel

end
end SPR.N9.Quartet

