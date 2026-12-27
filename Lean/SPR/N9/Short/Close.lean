import SPR.N9.Short.Packet
import SPR.N9.Short.Four
import SPR.N9.DoubleFour.Close

/-!
# Both single-end orientations of the six-mark plus double-four pattern
-/

namespace SPR.N9.Short

theorem Packet.no_four {d : Pattern} {rev : Bool} (P : Packet d rev)
    (ha : d.twice (if rev then 7 else 1)) (hu : d.twice (if rev then 6 else 2))
    (hf : d.twice 4) (hx : d.twice (if rev then 3 else 5)) : False := by
  obtain ⟨⟨a⟩,⟨b⟩⟩ := P.pair 1 (by decide) (by decide) ha
  obtain ⟨⟨u⟩,⟨v⟩⟩ := P.pair 2 (by decide) (by decide) hu
  obtain ⟨⟨f⟩,⟨g⟩⟩ := P.pair 4 (by decide) (by decide) (by cases rev <;> exact hf)
  obtain ⟨⟨x⟩,⟨y⟩⟩ := P.pair 5 (by decide) (by decide) hx
  exact Layout.no_four ⟨_,P.valid,a,b,u,v,x,y⟩ f g

def direct : Exclusion where
  test d := !d.chart.zero && d.chart.top && d.twice 1 &&
    d.twice 2 && d.twice 4 && d.twice 5
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hf⟩,hx⟩ := h
    obtain ⟨P⟩ := at_top R hz ht
    exact P.no_four ha hu hf hx

def reciprocal : Exclusion where
  test d := d.chart.zero && !d.chart.top && d.twice 7 &&
    d.twice 6 && d.twice 4 && d.twice 3
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hf⟩,hx⟩ := h
    obtain ⟨P⟩ := at_origin R hz ht
    exact P.no_four ha hu hf hx

def exclusion : Exclusion := DoubleFour.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 7000000 in
-- The physical orientations are counted separately.
theorem count : exclusion.remaining.length = 95 := by decide +kernel

end SPR.N9.Short

