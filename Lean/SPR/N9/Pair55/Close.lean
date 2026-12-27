import SPR.N9.Pair55.Conflict
import SPR.N9.Crown.Close

/-!
# Pairs in cells 1, 2 and 5 with one outer contact in either regular chart

The reciprocal case uses both quartic widths of the original frame.
-/

namespace SPR.N9.Pair55

open Normal Crown

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 0 true &&
    d.twice 1 && d.twice 2 && d.twice 5
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hu⟩,hx⟩ := h
    obtain ⟨τ⟩ := R.marked hτ
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    exact Layout.no_five ⟨_,raw_valid R hz ht,rawPin ht a,rawPin ht c,
      rawPin ht u,rawPin ht v,rawPin ht x,rawPin ht y⟩ (rawPin ht τ)

def reciprocal : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 8 false &&
    d.twice 7 && d.twice 6 && d.twice 3
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hu⟩,hx⟩ := h
    obtain ⟨τ⟩ := R.marked hτ
    obtain ⟨⟨c⟩,⟨a⟩⟩ := R.twice ha
    obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice hu
    obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice hx
    have hv := raw_valid R hz ht
    exact Layout.no_five ⟨_,hv.flip,
      Pin.reverse hv (by decide) (by decide) (rawPin ht a),
      Pin.reverse hv (by decide) (by decide) (rawPin ht c),
      Pin.reverse hv (by decide) (by decide) (rawPin ht u),
      Pin.reverse hv (by decide) (by decide) (rawPin ht v),
      Pin.reverse hv (by decide) (by decide) (rawPin ht x),
      Pin.reverse hv (by decide) (by decide) (rawPin ht y)⟩
      (Pin.reverse hv (by decide) (by decide) (rawPin ht τ))

def exclusion : Exclusion := Crown.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 6000000 in
-- Independent of the enumeration used during exploration.
theorem count : exclusion.remaining.length = 101 := by decide +kernel

end SPR.N9.Pair55



