import SPR.N9.Head.Conflict
import SPR.N9.Shift.Origin
import SPR.N9.Shift.Reverse
import SPR.N9.Outside.Close

/-!
# Eliminate both orientations of the shifted seven-contact pattern

Only the displayed seven marks are prescribed. The other two
positive rows and the endpoint do not enter the inequalities.
-/

namespace SPR.N9.Head

open Shift

def direct : Exclusion where
  test d := d.chart.zero && !d.chart.top && d.marked 1 true &&
    d.twice 2 && d.twice 3 && d.twice 4
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hu⟩,hx⟩ := h
    obtain ⟨f,hf⟩ := cancel R hz ht
    obtain ⟨τ⟩ := R.marked hτ
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    exact Layout.false ⟨_,hf.valid,hf.pin τ,hf.pin a,hf.pin c,hf.pin u,hf.pin v,
      hf.pin x,hf.pin y⟩

def reciprocal : Exclusion where
  test d := !d.chart.zero && d.chart.top && d.marked 7 false &&
    d.twice 6 && d.twice 5 && d.twice 4
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hu⟩,hx⟩ := h
    obtain ⟨τ⟩ := R.marked hτ
    obtain ⟨⟨c⟩,⟨a⟩⟩ := R.twice ha
    obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice hu
    obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice hx
    exact Layout.false ⟨_,invert_valid R hz ht,
      Shift.reverse hz ht (by decide) (by decide) τ,
      Shift.reverse hz ht (by decide) (by decide) a,
      Shift.reverse hz ht (by decide) (by decide) c,
      Shift.reverse hz ht (by decide) (by decide) u,
      Shift.reverse hz ht (by decide) (by decide) v,
      Shift.reverse hz ht (by decide) (by decide) x,
      Shift.reverse hz ht (by decide) (by decide) y⟩

def exclusion : Exclusion := Outside.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 5000000 in
-- Compute both orientations against the full list of five charts.
theorem count : exclusion.remaining.length = 114 := by decide +kernel

end SPR.N9.Head

