import SPR.N9.Gateway.Shifted
import SPR.N9.LongPair.Contradiction

/-!
# The regular opening with two contacts in the second band
-/
namespace SPR.N9.Gateway
noncomputable section

open SPR.General Polynomial Normal

def regular (d : Pattern) := !d.chart.zero && !d.chart.top && d.marked 1 true &&
  d.marked 2 false && d.marked 2 true && d.twice 3 && d.marked 4 false &&
  d.marked 5 true && d.twice 6 && d.marked 8 false

/-- Only the regular orientation has the required degree bound on the odd width. -/
theorem reject {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : regular d) : False := by
  simp only [regular,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hb⟩,hu⟩,hv⟩,hg⟩,hw⟩,hp⟩,he⟩ := h
  obtain ⟨a⟩ := R.marked ha
  obtain ⟨b'⟩ := R.marked hb
  obtain ⟨u⟩ := R.marked hu
  obtain ⟨⟨v⟩,⟨f⟩⟩ := R.twice hv
  obtain ⟨g⟩ := R.marked hg
  obtain ⟨w⟩ := R.marked hw
  obtain ⟨⟨p⟩,⟨q⟩⟩ := R.twice hp
  obtain ⟨e⟩ := R.marked he
  exact LongPair.Chart.impossible ⟨K,b,d,R,hz,ht,.late a b',u,v,f,g,w,p,q,e⟩

theorem reject_all {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : (direct d || reciprocal d || regular d) = true) : False := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with hl | hr
    · exact (direct_chart R hl).elim Terminal.Chart.impossible
    · exact (reciprocal_chart R hr).elim Terminal.Chart.impossible
  · exact reject R h

end
end SPR.N9.Gateway
