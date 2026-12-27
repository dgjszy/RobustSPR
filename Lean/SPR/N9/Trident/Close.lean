import SPR.N9.Trident.Real
import SPR.N9.Trident.Harm
import SPR.N9.Trident.First
import SPR.N9.Trident.Second
import SPR.N8.QuarticCost.Supply
import SPR.N9.Initial.Close

/-!
# The opposite triple in the two actual nonic charts
-/

namespace SPR.N9.Trident

noncomputable section

open Shift Physical
open SPR.N8.QuarticCost (supply)

/-- The early corner and both late contacts lie on one upper spectrum. -/
theorem impossible (B : Spur.Source true) (q : Pin B.D 3 true) : False := by
  obtain ⟨F,h,⟨A⟩⟩ := real B q
  obtain ⟨I⟩ := F.interp
  obtain ⟨P⟩ := I.projection
  obtain ⟨R⟩ := P.coords
  have hm := (Slant.negative h).2
  obtain ⟨V,U⟩ := window R h hm
  have hh := (U.harm A).2
  obtain ⟨Q⟩ := supply V (thresholdZ U A hh) (Physical.cap U hm) (cap' U hm)
  rcases le_or_gt (2 * V.J) V.O with ho|ho
  · exact excludeO U A hh Q ho
  · exact excludeK U A hh Q ho

def direct : Exclusion where
  test d := d.chart.zero && !d.chart.top && d.marked 1 true && d.marked 2 false &&
    d.marked 3 true && d.twice 4 && d.twice 5 && d.twice 7
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hc⟩,hq⟩,hu⟩,hx⟩,hm⟩ := h
    obtain ⟨f,hf⟩ := cancel R hz ht
    obtain ⟨a⟩ := R.marked ha
    obtain ⟨c⟩ := R.marked hc
    obtain ⟨q⟩ := R.marked hq
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    obtain ⟨⟨m⟩,⟨p⟩⟩ := R.twice hm
    exact impossible ⟨_,hf.valid,hf.pin a,hf.pin c,hf.pin u,hf.pin v,
      hf.pin x,hf.pin y,hf.pin m,hf.pin p⟩ (hf.pin q)

def reciprocal : Exclusion where
  test d := !d.chart.zero && d.chart.top && d.marked 7 false && d.marked 6 true &&
    d.marked 5 false && d.twice 4 && d.twice 3 && d.twice 1
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hc⟩,hq⟩,hu⟩,hx⟩,hm⟩ := h
    obtain ⟨a⟩ := R.marked ha
    obtain ⟨c⟩ := R.marked hc
    obtain ⟨q⟩ := R.marked hq
    obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice hu
    obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice hx
    obtain ⟨⟨p⟩,⟨m⟩⟩ := R.twice hm
    exact impossible ⟨_,invert_valid R hz ht,
      Shift.reverse hz ht (by decide) (by decide) a,
      Shift.reverse hz ht (by decide) (by decide) c,
      Shift.reverse hz ht (by decide) (by decide) u,
      Shift.reverse hz ht (by decide) (by decide) v,
      Shift.reverse hz ht (by decide) (by decide) x,
      Shift.reverse hz ht (by decide) (by decide) y,
      Shift.reverse hz ht (by decide) (by decide) m,
      Shift.reverse hz ht (by decide) (by decide) p⟩
      (Shift.reverse hz ht (by decide) (by decide) q)

def exclusion : Exclusion := Initial.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 10000000 in
-- The membership test includes the true reciprocal endpoint flags.
theorem count : exclusion.remaining.length = 46 := by decide +kernel

end
end SPR.N9.Trident

