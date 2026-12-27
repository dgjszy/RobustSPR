import SPR.N9.Minor.Decrease
import SPR.N9.Minor.Increase
import SPR.N9.Quartet.Close
import SPR.N9.Normal.Reverse

/-!
# Two opposite derivative signs on the physical 2233448 configuration
-/

namespace SPR.N9.Minor

noncomputable section

open Normal

/-- Two early marks give strict increase, five later ones strict decrease. -/
theorem impossible (L : Frame) : False := L.increase.not_ge L.decrease.le

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.twice 2 && d.twice 3 &&
    d.twice 4 && d.marked 8 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,h₂⟩,h₃⟩,h₄⟩,h₈⟩ := h
    obtain ⟨⟨a⟩,⟨u⟩⟩ := R.twice h₂
    obtain ⟨⟨v⟩,⟨f⟩⟩ := R.twice h₃
    obtain ⟨⟨g⟩,⟨w⟩⟩ := R.twice h₄
    obtain ⟨q⟩ := R.marked h₈
    exact (choose (raw_valid R hz ht) (rawPin ht a) (rawPin ht u)
      (rawPin ht v) (rawPin ht f) (rawPin ht g) (rawPin ht w) (rawPin ht q)).elim impossible

def reciprocal : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.twice 6 && d.twice 5 &&
    d.twice 4 && d.marked 0 true
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,h₆⟩,h₅⟩,h₄⟩,h₀⟩ := h
    have hv := raw_valid R hz ht
    obtain ⟨⟨u⟩,⟨a⟩⟩ := R.twice h₆
    obtain ⟨⟨f⟩,⟨v⟩⟩ := R.twice h₅
    obtain ⟨⟨w⟩,⟨g⟩⟩ := R.twice h₄
    obtain ⟨q⟩ := R.marked h₀
    exact (choose hv.flip
      (Pin.reverse hv (by decide) (by decide) (rawPin ht a))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht u))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht v))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht f))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht g))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht w))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht q))).elim impossible

def exclusion : Exclusion := (Quartet.exclusion.merge direct).merge reciprocal

set_option maxHeartbeats 12000000 in
-- The list enumerates all previous discharges as well.
theorem count : exclusion.remaining.length = 33 := by decide +kernel
end
end SPR.N9.Minor

