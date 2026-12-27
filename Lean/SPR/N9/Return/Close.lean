import SPR.N9.Return.Impossible
import SPR.N9.Roof.Close

/-!
# The physical orientation with suffix 778
-/

namespace SPR.N9.Return

open Normal

/-- Monicity fixes both leading odd coefficients only in the physical orientation. -/
def suffix : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.twice 7 && d.marked 8 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hz,ht⟩,hp⟩,hq⟩ := h
    obtain ⟨⟨y⟩,⟨m⟩⟩ := R.twice hp
    obtain ⟨q⟩ := R.marked hq
    exact Frame.impossible ⟨_,raw_valid R hz ht,raw_monic R,
      rawPin ht y,rawPin ht m,rawPin ht q⟩

def exclusion : Exclusion := Roof.exclusion.merge suffix

set_option maxHeartbeats 10000000 in
-- Recompute the surviving physical patterns with all prior exclusions.
theorem count : exclusion.remaining.length = 62 := by decide +kernel

end SPR.N9.Return

