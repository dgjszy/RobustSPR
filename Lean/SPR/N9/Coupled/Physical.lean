import SPR.N9.Words.Stage
import SPR.N9.LongPair.Contradiction

/-!
# Rule out all physical realizations with the moved comparison
-/
namespace SPR.N9.Coupled
noncomputable section

open SPR.General Polynomial Normal

def direct (d : Pattern) := !d.chart.zero && !d.chart.top && d.marked 0 true &&
  d.twice 2 && d.twice 3 && d.marked 4 false && d.marked 5 true &&
  d.twice 6 && d.marked 8 false

/-- A two-value exchange in a physical chart. No limit selection is used. -/
theorem reject {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : direct d) : False := by
  simp only [direct,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hv⟩,hg⟩,hw⟩,hp⟩,he⟩ := h
  obtain ⟨a⟩ := R.marked ha
  obtain ⟨⟨b'⟩,⟨u⟩⟩ := R.twice hu
  obtain ⟨⟨v⟩,⟨f⟩⟩ := R.twice hv
  obtain ⟨g⟩ := R.marked hg
  obtain ⟨w⟩ := R.marked hw
  obtain ⟨⟨p⟩,⟨q⟩⟩ := R.twice hp
  obtain ⟨e⟩ := R.marked he
  exact LongPair.Chart.impossible ⟨K,b,d,R,hz,ht,.moved a b',u,v,f,g,w,p,q,e⟩

def sector : Exclusion where
  test := direct
  reject := by
    intro K b d R h
    exact reject R h

end
end SPR.N9.Coupled
