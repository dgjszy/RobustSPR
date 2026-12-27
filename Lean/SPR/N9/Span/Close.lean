import SPR.N9.Span.Forbid
import SPR.N9.Shift.Origin
import SPR.N9.Shift.Reverse
import SPR.N9.Prism.Close

/-!
# The shifted word and its reciprocal, with both changes of edge checked
-/

namespace SPR.N9.Span

noncomputable section

open Shift

def direct : Exclusion where
  test d := d.chart.zero && !d.chart.top && d.marked 1 true &&
    d.twice 2 && d.twice 3 && d.twice 6 && d.marked 4 false && d.marked 5 true
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hu⟩,hx⟩,hr⟩,hw⟩ := h
    obtain ⟨f,hf⟩ := cancel R hz ht
    obtain ⟨τ⟩ := R.marked hτ
    obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    obtain ⟨r⟩ := R.marked hr
    obtain ⟨w⟩ := R.marked hw
    exact Layout.no_mixed ⟨_,hf.valid,hf.pin τ,hf.pin a,hf.pin c,hf.pin u,hf.pin v,
      hf.pin x,hf.pin y⟩ (hf.pin r) (hf.pin w)

def reciprocal : Exclusion where
  test d := !d.chart.zero && d.chart.top && d.marked 7 false &&
    d.twice 6 && d.twice 5 && d.twice 2 && d.marked 4 true && d.marked 3 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hu⟩,hx⟩,hr⟩,hw⟩ := h
    obtain ⟨τ⟩ := R.marked hτ
    obtain ⟨⟨c⟩,⟨a⟩⟩ := R.twice ha
    obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice hu
    obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice hx
    obtain ⟨r⟩ := R.marked hr
    obtain ⟨w⟩ := R.marked hw
    exact Layout.no_mixed ⟨_,invert_valid R hz ht,
      Shift.reverse hz ht (by decide) (by decide) τ,
      Shift.reverse hz ht (by decide) (by decide) a,
      Shift.reverse hz ht (by decide) (by decide) c,
      Shift.reverse hz ht (by decide) (by decide) u,
      Shift.reverse hz ht (by decide) (by decide) v,
      Shift.reverse hz ht (by decide) (by decide) x,
      Shift.reverse hz ht (by decide) (by decide) y⟩
        (Shift.reverse hz ht (by decide) (by decide) r)
        (Shift.reverse hz ht (by decide) (by decide) w)

def exclusion : Exclusion := Prism.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 9000000 in
-- Count the remaining charts by kernel reduction.
theorem count : exclusion.remaining.length = 75 := by decide +kernel

end
end SPR.N9.Span

