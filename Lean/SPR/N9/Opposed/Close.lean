import SPR.N9.Opposed.Join
import SPR.N9.Opposed.Estimate
import SPR.N9.Relay.Close

/-!
# Opposite saturated corners with two contacts between them
-/

namespace SPR.N9.Opposed

noncomputable section


open Normal

namespace Layout

variable (L : Layout)

include L in
theorem impossible : False := by
  obtain ⟨R⟩ := L.source
  obtain ⟨g,hg⟩ := L.k_form
  obtain ⟨w,hw⟩ := L.sample false
  have h := (R.signs hg hw).1
  have hc := R.read.2
  have ht : R.window.m ≤ 4 := R.m.first_cap (L.lone L.upos)
  exact (hc.reverse R.window.cut (R.window.sign h R.m ht hc.positive)).not_ge R.positive.le

end Layout

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 0 true && d.marked 8 false &&
    d.twice 2 && d.twice 3 && d.twice 4 && d.twice 6
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,h₀⟩,h₈⟩,ha⟩,hu⟩,hx⟩,hm⟩ := h
    obtain ⟨τ⟩ := R.marked h₀
    obtain ⟨w⟩ := R.marked h₈
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    obtain ⟨⟨m⟩,⟨p⟩⟩ := R.twice hm
    have ok := raw_valid R hz ht
    exact Layout.impossible ⟨_,ok,rawPin ht τ,rawPin ht a,rawPin ht c,
      rawPin ht u,rawPin ht v,rawPin ht x,rawPin ht y,rawPin ht m,rawPin ht p,rawPin ht w⟩

def reciprocal : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 0 true && d.marked 8 false &&
    d.twice 2 && d.twice 5 && d.twice 4 && d.twice 6
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,h₀⟩,h₈⟩,ha⟩,hu⟩,hx⟩,hm⟩ := h
    obtain ⟨τ⟩ := R.marked h₀
    obtain ⟨w⟩ := R.marked h₈
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    obtain ⟨⟨m⟩,⟨p⟩⟩ := R.twice hm
    have ok := raw_valid R hz ht
    exact Layout.impossible ⟨_,ok.flip,
      Pin.reverse ok (by decide) (by decide) (rawPin ht w),
      Pin.reverse ok (by decide) (by decide) (rawPin ht p),
      Pin.reverse ok (by decide) (by decide) (rawPin ht m),
      Pin.reverse ok (by decide) (by decide) (rawPin ht v),
      Pin.reverse ok (by decide) (by decide) (rawPin ht u),
      Pin.reverse ok (by decide) (by decide) (rawPin ht y),
      Pin.reverse ok (by decide) (by decide) (rawPin ht x),
      Pin.reverse ok (by decide) (by decide) (rawPin ht c),
      Pin.reverse ok (by decide) (by decide) (rawPin ht a),
      Pin.reverse ok (by decide) (by decide) (rawPin ht τ)⟩

def exclusion : Exclusion := Relay.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 9000000 in
-- Compute the surviving patterns in all five charts.
theorem count : exclusion.remaining.length = 71 := by decide +kernel

end
end SPR.N9.Opposed

