import SPR.N9.LongPair.Contradiction
import SPR.N9.Terminal.Close

/-!
# Eliminating the direct regular word with a terminal double pair
-/
namespace SPR.N9.LongPair
noncomputable section

open SPR.General Polynomial Normal

def direct (d : Pattern) := !d.chart.zero && !d.chart.top && d.marked 0 true &&
  d.marked 1 false && d.marked 2 true && d.twice 3 && d.marked 4 false &&
  d.marked 5 true && d.twice 6 && d.marked 8 false

/-- Only the direct orientation has the required degree bound on the odd width. -/
theorem reject {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : direct d) : False := by
  simp only [direct,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hb⟩,hu⟩,hv⟩,hg⟩,hw⟩,hp⟩,he⟩ := h
  obtain ⟨a⟩ := R.marked ha
  obtain ⟨b'⟩ := R.marked hb
  obtain ⟨u⟩ := R.marked hu
  obtain ⟨⟨v⟩,⟨f⟩⟩ := R.twice hv
  obtain ⟨g⟩ := R.marked hg
  obtain ⟨w⟩ := R.marked hw
  obtain ⟨⟨p⟩,⟨q⟩⟩ := R.twice hp
  obtain ⟨e⟩ := R.marked he
  exact Chart.impossible ⟨K,b,d,R,hz,ht,.early a b',u,v,f,g,w,p,q,e⟩

def sector : Exclusion where
  test := direct
  reject := by
    intro K b d R h
    exact reject R h

def exclusion : Exclusion := Terminal.exclusion.merge sector

set_option maxHeartbeats 26000000 in
/-- Recompute from the entire initial list. -/
theorem count : exclusion.remaining.length = 20 := by
  decide +kernel

end
end SPR.N9.LongPair
