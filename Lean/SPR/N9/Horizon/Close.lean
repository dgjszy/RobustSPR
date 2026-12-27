import SPR.N9.Horizon.Source
import SPR.N9.Hub.Close

/-!
# The prefix 01122 and its exact reciprocal

The reciprocal case uses both quartic widths of the original frame.
-/

namespace SPR.N9.Horizon

open Normal Crown

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 0 true &&
    d.twice 1 && d.twice 2
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hu⟩ := h
    obtain ⟨τ⟩ := R.marked hτ
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    exact Layout.no_initial (m := 2) ⟨_,raw_valid R hz ht,rawPin ht a,rawPin ht c,
      rawPin ht u,rawPin ht v,rawPin ht u,rawPin ht v⟩ (rawPin ht τ)

def reciprocal : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 8 false &&
    d.twice 7 && d.twice 6
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hu⟩ := h
    obtain ⟨τ⟩ := R.marked hτ
    obtain ⟨⟨c⟩,⟨a⟩⟩ := R.twice ha
    obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice hu
    have hv := raw_valid R hz ht
    exact Layout.no_initial (m := 2) ⟨_,hv.flip,
      Pin.reverse hv (by decide) (by decide) (rawPin ht a),
      Pin.reverse hv (by decide) (by decide) (rawPin ht c),
      Pin.reverse hv (by decide) (by decide) (rawPin ht u),
      Pin.reverse hv (by decide) (by decide) (rawPin ht v),
      Pin.reverse hv (by decide) (by decide) (rawPin ht u),
      Pin.reverse hv (by decide) (by decide) (rawPin ht v)⟩
      (Pin.reverse hv (by decide) (by decide) (rawPin ht τ))

def exclusion : Exclusion := Hub.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 8500000 in
-- Independent of the enumeration used during exploration.
theorem count : exclusion.remaining.length = 80 := by decide +kernel

end SPR.N9.Horizon




