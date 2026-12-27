import SPR.N9.Shift.Origin
import SPR.N9.Shift.Reverse
import SPR.N9.Pole44.Chart

/-!
# From a realized chart or its actual reciprocal to the same nine positions
-/
namespace SPR.N9.Pole44
noncomputable section

open Shift SPR.General Polynomial

def direct (d : Pattern) := d.chart.zero && !d.chart.top && d.marked 1 true &&
  d.twice 2 && d.marked 3 false && d.marked 4 true && d.twice 5 && d.twice 7

def reciprocal (d : Pattern) := !d.chart.zero && d.chart.top && d.marked 7 false &&
  d.twice 6 && d.marked 5 true && d.marked 4 false && d.twice 3 && d.twice 1

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)

include R

theorem direct_chart (h : direct d) : ∃ C : Chart, C.row = 7 := by
  simp only [direct,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hw⟩,hv⟩,hx⟩,hm⟩ := h
  obtain ⟨f,hf⟩ := cancel R hz ht
  obtain ⟨τ⟩ := R.marked hτ
  obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
  obtain ⟨w⟩ := R.marked hw
  obtain ⟨v⟩ := R.marked hv
  obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
  obtain ⟨⟨m⟩,⟨p⟩⟩ := R.twice hm
  exact ⟨⟨_,hf.valid,hf.pin τ,hf.pin a,hf.pin c,hf.pin w,hf.pin v,hf.pin x,hf.pin y,
    7,by decide,le_rfl,hf.pin m,hf.pin p⟩,rfl⟩

theorem reciprocal_chart (h : reciprocal d) : ∃ C : Chart, C.row = 7 := by
  simp only [reciprocal,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hw⟩,hv⟩,hx⟩,hm⟩ := h
  obtain ⟨τ⟩ := R.marked hτ
  obtain ⟨⟨c⟩,⟨a⟩⟩ := R.twice ha
  obtain ⟨w⟩ := R.marked hw
  obtain ⟨v⟩ := R.marked hv
  obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice hx
  obtain ⟨⟨p⟩,⟨m⟩⟩ := R.twice hm
  exact ⟨⟨_,invert_valid R hz ht,
    Shift.reverse hz ht (by decide) (by decide) τ,
    Shift.reverse hz ht (by decide) (by decide) a,
    Shift.reverse hz ht (by decide) (by decide) c,
    Shift.reverse hz ht (by decide) (by decide) w,
    Shift.reverse hz ht (by decide) (by decide) v,
    Shift.reverse hz ht (by decide) (by decide) x,
    Shift.reverse hz ht (by decide) (by decide) y,
    7,by decide,le_rfl,Shift.reverse hz ht (by decide) (by decide) m,
    Shift.reverse hz ht (by decide) (by decide) p⟩,rfl⟩
end
end SPR.N9.Pole44
