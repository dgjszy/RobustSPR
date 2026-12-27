import SPR.N9.Prism.Forbid
import SPR.N9.Short.Packet
import SPR.N9.Arc.Close

/-!
# The single-end chiral pair, including its genuine reciprocal
-/

namespace SPR.N9.Prism

noncomputable section


open Short

theorem mixed {d : Pattern} {rev : Bool} (P : Packet d rev)
    (ha : d.twice (if rev then 7 else 1)) (hu : d.twice (if rev then 6 else 2))
    (hx : d.twice (if rev then 3 else 5))
    (hf : d.marked (if rev then 5 else 3) rev) (hg : d.marked 4 (!rev)) : False := by
  obtain ⟨⟨a⟩,⟨b⟩⟩ := P.pair 1 (by decide) (by decide) ha
  obtain ⟨⟨u⟩,⟨v⟩⟩ := P.pair 2 (by decide) (by decide) hu
  obtain ⟨⟨x⟩,⟨y⟩⟩ := P.pair 5 (by decide) (by decide) hx
  obtain ⟨f⟩ := P.read 3 false (by decide) (by decide) (by cases rev <;> exact hf)
  obtain ⟨g⟩ := P.read 4 true (by decide) (by decide) (by cases rev <;> exact hg)
  exact Layout.no_mixed ⟨_,P.valid,a,b,u,v,x,y⟩ f g

def direct : Exclusion where
  test d := !d.chart.zero && d.chart.top && d.twice 1 && d.twice 2 &&
    d.twice 5 && d.marked 3 false && d.marked 4 true
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hx⟩,hf⟩,hg⟩ := h
    obtain ⟨P⟩ := at_top R hz ht
    exact mixed P ha hu hx hf hg

def reciprocal : Exclusion where
  test d := d.chart.zero && !d.chart.top && d.twice 7 && d.twice 6 &&
    d.twice 3 && d.marked 5 true && d.marked 4 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hx⟩,hf⟩,hg⟩ := h
    obtain ⟨P⟩ := at_origin R hz ht
    exact mixed P ha hu hx hf hg

def exclusion : Exclusion := Arc.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 9000000 in
-- Both physical charts are counted after the earlier tests.
theorem count : exclusion.remaining.length = 77 := by decide +kernel

end
end SPR.N9.Prism

