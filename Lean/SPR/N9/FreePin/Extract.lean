import SPR.N9.Terminal.Extract
import SPR.N9.FreePin.Layout

/-!
# Two one-end charts with a missing second band
-/
namespace SPR.N9.FreePin
noncomputable section

open Polynomial Bands Ratio Shift

open SPR.General
def direct (d : Pattern) := d.chart.zero && !d.chart.top && d.marked 1 true &&
  d.marked 2 false && d.marked 2 true && d.twice 4 && d.marked 5 false &&
  d.marked 6 true && d.twice 7

def reciprocal (d : Pattern) := !d.chart.zero && d.chart.top && d.marked 7 false &&
  d.marked 6 true && d.marked 6 false && d.twice 4 && d.marked 3 true &&
  d.marked 2 false && d.twice 1

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
include R

/-- The chart keeps the original physical blocks and normalization. -/
theorem direct_source (h : direct d) : 
    ∃ C : Layout, ∃ f, C.D = Shift.origin R f := by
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
  refine ⟨⟨
    ⟨_,hf.valid,hf.pin u,hf.pin v,hf.pin x,hf.pin y,hf.pin p,hf.pin q⟩,
    hf.pin z,hf.pin a,hf.pin b⟩,f,rfl⟩

theorem direct_chart (h : direct d) : Nonempty Layout := by
  obtain ⟨C,_⟩ := direct_source R h
  exact ⟨C⟩

/-- The chart keeps the original physical blocks and normalization. -/
theorem reciprocal_source (h : reciprocal d) : 
    ∃ C : Layout, C.D = Shift.invert R := by
  simp only [reciprocal,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,hc⟩,ha⟩,hb⟩,hu⟩,hx⟩,hy⟩,hp⟩ := h
  obtain ⟨z⟩ := R.marked hc
  obtain ⟨a⟩ := R.marked ha
  obtain ⟨b⟩ := R.marked hb
  obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice hu
  obtain ⟨x⟩ := R.marked hx
  obtain ⟨y⟩ := R.marked hy
  obtain ⟨⟨q⟩,⟨p⟩⟩ := R.twice hp
  refine ⟨⟨⟨_,invert_valid R hz ht,
    Shift.reverse hz ht (by decide) (by decide) u,
    Shift.reverse hz ht (by decide) (by decide) v,
    Shift.reverse hz ht (by decide) (by decide) x,
    Shift.reverse hz ht (by decide) (by decide) y,
    Shift.reverse hz ht (by decide) (by decide) p,
    Shift.reverse hz ht (by decide) (by decide) q⟩,
    Shift.reverse hz ht (by decide) (by decide) z,
    Shift.reverse hz ht (by decide) (by decide) a,
    Shift.reverse hz ht (by decide) (by decide) b⟩,rfl⟩

theorem reciprocal_chart (h : reciprocal d) : Nonempty Layout := by
  obtain ⟨C,_⟩ := reciprocal_source R h
  exact ⟨C⟩

end
end SPR.N9.FreePin
