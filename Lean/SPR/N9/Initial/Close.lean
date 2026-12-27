import SPR.N9.Initial.Extract
import SPR.N9.Initial.Contact
import SPR.N9.Laurent.Close

/-!
# The two genuine early contacts and the terminal doublet in both directions
-/

namespace SPR.N9.Initial

noncomputable section

open Shift

/-- The extra initial mark is on the same true corner. -/
theorem impossible (B : Spur.Source true) (q : Pin B.D 2 true) : False := by
  obtain ⟨F,⟨Z⟩,h⟩ := extract B q
  obtain ⟨I⟩ := F.interp
  obtain ⟨P⟩ := I.projection
  obtain ⟨R⟩ := P.coords
  have hd := Slant.negative h
  exact Scan.impossible ⟨I,P,R⟩ Z hd.2 hd.1

def direct : Exclusion where
  test d := d.chart.zero && !d.chart.top && d.marked 1 true && d.twice 2 &&
    d.twice 4 && d.twice 5 && d.twice 7
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hc⟩,hu⟩,hx⟩,hm⟩ := h
    obtain ⟨f,hf⟩ := cancel R hz ht
    obtain ⟨a⟩ := R.marked ha
    obtain ⟨⟨c⟩,⟨q⟩⟩ := R.twice hc
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    obtain ⟨⟨m⟩,⟨p⟩⟩ := R.twice hm
    exact impossible ⟨_,hf.valid,hf.pin a,hf.pin c,hf.pin u,hf.pin v,
      hf.pin x,hf.pin y,hf.pin m,hf.pin p⟩ (hf.pin q)

def reciprocal : Exclusion where
  test d := !d.chart.zero && d.chart.top && d.marked 7 false && d.twice 6 &&
    d.twice 4 && d.twice 3 && d.twice 1
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hc⟩,hu⟩,hx⟩,hm⟩ := h
    obtain ⟨a⟩ := R.marked ha
    obtain ⟨⟨q⟩,⟨c⟩⟩ := R.twice hc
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

def exclusion : Exclusion := Laurent.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 10000000 in
-- The membership test includes the true reciprocal endpoint flags.
theorem count : exclusion.remaining.length = 48 := by decide +kernel

end
end SPR.N9.Initial


