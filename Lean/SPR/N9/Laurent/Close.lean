import SPR.N9.Laurent.Exclude
import SPR.N9.Shoulder.Close

/-!
# Two ordinary quartics rule out the terminal 56 pattern in both charts
-/

namespace SPR.N9.Laurent

noncomputable section

open Shift

/-- The neutral extra reading may lie on either side of the central pair. -/
theorem impossible (B : Spur.Source false) : False := by
  obtain ⟨F,_,hr,ht⟩ := B.actual
  obtain ⟨I⟩ := F.interp
  obtain ⟨P⟩ := I.projection
  obtain ⟨R⟩ := P.coords
  exact Frame.exclude ⟨F,I,P,R,hr,ht⟩

def direct : Exclusion where
  test d := d.chart.zero && !d.chart.top && d.marked 1 true && d.marked 2 false &&
    d.twice 4 && d.twice 5 && d.marked 6 false && d.marked 7 true
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hc⟩,hu⟩,hx⟩,hm⟩,hp⟩ := h
    obtain ⟨f,hf⟩ := cancel R hz ht
    obtain ⟨a⟩ := R.marked ha
    obtain ⟨c⟩ := R.marked hc
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    obtain ⟨m⟩ := R.marked hm
    obtain ⟨p⟩ := R.marked hp
    exact impossible ⟨_,hf.valid,hf.pin a,hf.pin c,hf.pin u,hf.pin v,
      hf.pin x,hf.pin y,hf.pin m,hf.pin p⟩

def reciprocal : Exclusion where
  test d := !d.chart.zero && d.chart.top && d.marked 7 false && d.marked 6 true &&
    d.twice 4 && d.twice 3 && d.marked 2 true && d.marked 1 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hc⟩,hu⟩,hx⟩,hm⟩,hp⟩ := h
    obtain ⟨a⟩ := R.marked ha
    obtain ⟨c⟩ := R.marked hc
    obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice hu
    obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice hx
    obtain ⟨m⟩ := R.marked hm
    obtain ⟨p⟩ := R.marked hp
    exact impossible ⟨_,invert_valid R hz ht,
      Shift.reverse hz ht (by decide) (by decide) a,
      Shift.reverse hz ht (by decide) (by decide) c,
      Shift.reverse hz ht (by decide) (by decide) u,
      Shift.reverse hz ht (by decide) (by decide) v,
      Shift.reverse hz ht (by decide) (by decide) x,
      Shift.reverse hz ht (by decide) (by decide) y,
      Shift.reverse hz ht (by decide) (by decide) m,
      Shift.reverse hz ht (by decide) (by decide) p⟩

def exclusion : Exclusion := Shoulder.exclusion.merge (direct.merge reciprocal)

set_option maxHeartbeats 10000000 in
-- The membership test includes the true reciprocal endpoint flags.
theorem count : exclusion.remaining.length = 50 := by decide +kernel

end
end SPR.N9.Laurent

