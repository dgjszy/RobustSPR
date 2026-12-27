import SPR.N9.Terminal.Front
import SPR.N9.Shift.Origin
import SPR.N9.Shift.Reverse

/-!
# Terminal double pairs on the original and reciprocal zero charts
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

open SPR.General
def direct (d : Pattern) := d.chart.zero && !d.chart.top && d.marked 1 true &&
  d.marked 2 false && d.marked 3 true && d.twice 4 && d.marked 5 false &&
  d.marked 6 true && d.twice 7

def reciprocal (d : Pattern) := !d.chart.zero && d.chart.top && d.marked 7 false &&
  d.marked 6 true && d.marked 5 false && d.twice 4 && d.marked 3 true &&
  d.marked 2 false && d.twice 1

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
include R

theorem direct_chart (h : direct d) : Nonempty Chart := by
  simp only [direct,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,hc⟩,ha⟩,hb⟩,hu⟩,hx⟩,hy⟩,hp⟩ := h
  obtain ⟨f,hf⟩ := Shift.cancel R hz ht
  obtain ⟨z⟩ := R.marked hc
  obtain ⟨a⟩ := R.marked ha
  obtain ⟨b⟩ := R.marked hb
  obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice hu
  obtain ⟨x⟩ := R.marked hx
  obtain ⟨y⟩ := R.marked hy
  obtain ⟨⟨p⟩,⟨q⟩⟩ := R.twice hp
  exact ⟨Terminal.Frame.ordinary
    ⟨_,hf.valid,hf.pin u,hf.pin v,hf.pin x,hf.pin y,hf.pin p,hf.pin q⟩ (hf.pin b)
    (.early (hf.pin z) (hf.pin a))⟩

theorem reciprocal_chart (h : reciprocal d) : Nonempty Chart := by
  simp only [reciprocal,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,hc⟩,ha⟩,hb⟩,hu⟩,hx⟩,hy⟩,hp⟩ := h
  obtain ⟨z⟩ := R.marked hc
  obtain ⟨a⟩ := R.marked ha
  obtain ⟨b⟩ := R.marked hb
  obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice hu
  obtain ⟨x⟩ := R.marked hx
  obtain ⟨y⟩ := R.marked hy
  obtain ⟨⟨q⟩,⟨p⟩⟩ := R.twice hp
  exact ⟨Terminal.Frame.ordinary ⟨_,invert_valid R hz ht,
    Shift.reverse hz ht (by decide) (by decide) u,
    Shift.reverse hz ht (by decide) (by decide) v,
    Shift.reverse hz ht (by decide) (by decide) x,
    Shift.reverse hz ht (by decide) (by decide) y,
    Shift.reverse hz ht (by decide) (by decide) p,
    Shift.reverse hz ht (by decide) (by decide) q⟩
    (Shift.reverse hz ht (by decide) (by decide) b)
    (.early (Shift.reverse hz ht (by decide) (by decide) z)
      (Shift.reverse hz ht (by decide) (by decide) a))⟩

end
end SPR.N9.Terminal
