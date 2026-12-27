import SPR.N9.Packet.Four
import SPR.N9.Short.Close

/-!
# Three adjacent initial pairs on both single-end charts
-/

namespace SPR.N9.Packet

theorem eliminate {d : Pattern} {rev : Bool} (P : Short.Packet d rev)
    (ha : d.twice (if rev then 7 else 1)) (hu : d.twice (if rev then 6 else 2))
    (hx : d.twice (if rev then 5 else 3))
    (hf : d.twice 4 || d.appears (if rev then 1 else 7)) : False := by
  obtain ⟨⟨a⟩,⟨b⟩⟩ := P.pair 1 (by decide) (by decide) ha
  obtain ⟨⟨u⟩,⟨v⟩⟩ := P.pair 2 (by decide) (by decide) hu
  obtain ⟨⟨x⟩,⟨y⟩⟩ := P.pair 3 (by decide) (by decide) hx
  let L : Short.Layout 3 := ⟨P.D,P.valid,a,b,u,v,x,y⟩
  rcases Bool.or_eq_true_iff.mp hf with h|h
  · obtain ⟨⟨f⟩,⟨g⟩⟩ := P.pair 4 (by decide) (by decide) (by cases rev <;> exact h)
    exact L.no_middle f g
  obtain ⟨up,hp⟩ : ∃ up, Nonempty (Short.Pin P.D 7 up) := by
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact ⟨rev,P.read 7 rev (by decide) (by decide) (by cases rev <;> exact h)⟩
    exact ⟨!rev,P.read 7 (!rev) (by decide) (by decide) (by cases rev <;> exact h)⟩
  obtain ⟨p⟩ := hp
  exact L.no_seven p

def direct : Exclusion where
  test d := !d.chart.zero && d.chart.top && d.twice 1 &&
    d.twice 2 && d.twice 3 && (d.twice 4 || d.appears 7)
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hx⟩,hf⟩ := h
    obtain ⟨P⟩ := Short.at_top R hz ht
    exact eliminate P ha hu hx hf

def reciprocal : Exclusion where
  test d := d.chart.zero && !d.chart.top && d.twice 7 &&
    d.twice 6 && d.twice 5 && (d.twice 4 || d.appears 1)
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hx⟩,hf⟩ := h
    obtain ⟨P⟩ := Short.at_origin R hz ht
    exact eliminate P ha hu hx hf

def exclusion : Exclusion := Short.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 7600000 in
-- Kernel reduction visits each chart once with the two added tests.
theorem count : exclusion.remaining.length = 89 := by decide +kernel

end SPR.N9.Packet

