import SPR.N9.DoubleFour.Regular
import SPR.N9.Pair55.Close

/-!
# The common fourth-cell obstruction with six marked regular contacts

The reciprocal case uses both quartic widths of the original frame.
-/

namespace SPR.N9.DoubleFour

open Normal Crown

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.twice 4 &&
    d.twice 1 && d.twice 2 && d.twice 5
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hu⟩,hx⟩ := h
    obtain ⟨⟨f⟩,⟨g⟩⟩ := R.twice hτ
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    exact Layout.no_four ⟨_,raw_valid R hz ht,rawPin ht a,rawPin ht c,
      rawPin ht u,rawPin ht v,rawPin ht x,rawPin ht y⟩ (rawPin ht f) (rawPin ht g)

def reciprocal : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.twice 4 &&
    d.twice 7 && d.twice 6 && d.twice 3
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hu⟩,hx⟩ := h
    obtain ⟨⟨g⟩,⟨f⟩⟩ := R.twice hτ
    obtain ⟨⟨c⟩,⟨a⟩⟩ := R.twice ha
    obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice hu
    obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice hx
    have hv := raw_valid R hz ht
    exact Layout.no_four ⟨_,hv.flip,
      Pin.reverse hv (by decide) (by decide) (rawPin ht a),
      Pin.reverse hv (by decide) (by decide) (rawPin ht c),
      Pin.reverse hv (by decide) (by decide) (rawPin ht u),
      Pin.reverse hv (by decide) (by decide) (rawPin ht v),
      Pin.reverse hv (by decide) (by decide) (rawPin ht x),
      Pin.reverse hv (by decide) (by decide) (rawPin ht y)⟩
      (Pin.reverse hv (by decide) (by decide) (rawPin ht f))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht g))

def exclusion : Exclusion := Pair55.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 6000000 in
-- Independent of the enumeration used during exploration.
theorem count : exclusion.remaining.length = 97 := by decide +kernel

end SPR.N9.DoubleFour




