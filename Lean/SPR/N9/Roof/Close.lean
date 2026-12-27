import SPR.N9.Roof.Forbid
import SPR.N9.Roof.Certificate
import SPR.N9.Opposed.Close

/-!
# Nonic two-window exclusion in both orientations

The reciprocal case uses both quartic widths of the original frame.
-/

namespace SPR.N9.Roof

open Normal Crown

theorem forbid (L : Layout 5) (f : Pin L.D 3 false) (g : Pin L.D 4 true) : False := by
  obtain ⟨F,h⟩ := L.two_windows f g
  exact impossible F h

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top &&
    d.twice 1 && d.twice 2 && d.twice 5 && d.marked 3 false && d.marked 4 true
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hx⟩,hf⟩,hg⟩ := h
    obtain ⟨f⟩ := R.marked hf
    obtain ⟨g⟩ := R.marked hg
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    exact forbid ⟨_,raw_valid R hz ht,rawPin ht a,rawPin ht c,
      rawPin ht u,rawPin ht v,rawPin ht x,rawPin ht y⟩ (rawPin ht f) (rawPin ht g)

def reciprocal : Exclusion where
  test d := !d.chart.zero && !d.chart.top &&
    d.twice 7 && d.twice 6 && d.twice 3 && d.marked 5 true && d.marked 4 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hx⟩,hf⟩,hg⟩ := h
    obtain ⟨f⟩ := R.marked hf
    obtain ⟨g⟩ := R.marked hg
    obtain ⟨⟨c⟩,⟨a⟩⟩ := R.twice ha
    obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice hu
    obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice hx
    have hv := raw_valid R hz ht
    exact forbid ⟨_,hv.flip,
      Pin.reverse hv (by decide) (by decide) (rawPin ht a),
      Pin.reverse hv (by decide) (by decide) (rawPin ht c),
      Pin.reverse hv (by decide) (by decide) (rawPin ht u),
      Pin.reverse hv (by decide) (by decide) (rawPin ht v),
      Pin.reverse hv (by decide) (by decide) (rawPin ht x),
      Pin.reverse hv (by decide) (by decide) (rawPin ht y)⟩
      (Pin.reverse hv (by decide) (by decide) (rawPin ht f))
      (Pin.reverse hv (by decide) (by decide) (rawPin ht g))

def exclusion : Exclusion := Opposed.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 9000000 in
-- Independent of the enumeration used during exploration.
theorem count : exclusion.remaining.length = 69 := by decide +kernel

end SPR.N9.Roof





