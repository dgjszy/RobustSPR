import SPR.N9.Shoulder.Contradiction
import SPR.N9.Return.Close

/-!
# The three consecutive pairs and the upper seventh-cell reading in either single-end chart
-/

namespace SPR.N9.Shoulder

open Shift

def direct : Exclusion where
  test d := d.chart.zero && !d.chart.top && d.twice 3 &&
    d.twice 4 && d.twice 5 && d.marked 7 true
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hx⟩,hp⟩ := h
    obtain ⟨f,hf⟩ := cancel R hz ht
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    obtain ⟨p⟩ := R.marked hp
    exact impossible ⟨_,hf.valid,hf.pin a,hf.pin c,hf.pin u,hf.pin v,
      hf.pin x,hf.pin y⟩ (hf.pin p)

def reciprocal : Exclusion where
  test d := !d.chart.zero && d.chart.top && d.twice 5 &&
    d.twice 4 && d.twice 3 && d.marked 1 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hu⟩,hx⟩,hp⟩ := h
    obtain ⟨⟨c⟩,⟨a⟩⟩ := R.twice ha
    obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice hu
    obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice hx
    obtain ⟨p⟩ := R.marked hp
    exact impossible ⟨_,invert_valid R hz ht,
      Shift.reverse hz ht (by decide) (by decide) a,
      Shift.reverse hz ht (by decide) (by decide) c,
      Shift.reverse hz ht (by decide) (by decide) u,
      Shift.reverse hz ht (by decide) (by decide) v,
      Shift.reverse hz ht (by decide) (by decide) x,
      Shift.reverse hz ht (by decide) (by decide) y⟩
      (Shift.reverse hz ht (by decide) (by decide) p)

def exclusion : Exclusion := Return.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 10000000 in
-- Two orientations applied to the full finite set of initial charts.
theorem count : exclusion.remaining.length = 54 := by decide +kernel

end SPR.N9.Shoulder


