import SPR.N9.Pole44.Joint

/-!
# The two charts ending in a single upper contact
-/
namespace SPR.N9.Single
noncomputable section

open Pole44 Shift SPR.General Polynomial

def direct (d : Pattern) := d.chart.zero && !d.chart.top && d.marked 1 true &&
  d.twice 2 && d.marked 3 false && d.marked 4 true && d.twice 5 && d.marked 6 false && d.marked 7 true

def reciprocal (d : Pattern) := !d.chart.zero && d.chart.top && d.marked 7 false &&
  d.twice 6 && d.marked 5 true && d.marked 4 false && d.twice 3 && d.marked 2 true && d.marked 1 false

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)

include R

/-- The chart keeps the original physical blocks and normalization. -/
theorem direct_source (h : direct d) : 
    ∃ C : Pole44.Chart, C.row = 6 ∧ ∃ f, C.D = Shift.origin R f := by
  simp only [direct,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hw⟩,hv⟩,hx⟩,hm⟩,hp⟩ := h
  obtain ⟨f,hf⟩ := cancel R hz ht
  obtain ⟨τ⟩ := R.marked hτ
  obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice ha
  obtain ⟨w⟩ := R.marked hw
  obtain ⟨v⟩ := R.marked hv
  obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
  obtain ⟨m⟩ := R.marked hm
  obtain ⟨p⟩ := R.marked hp
  exact ⟨⟨_,hf.valid,hf.pin τ,hf.pin a,hf.pin c,hf.pin w,hf.pin v,hf.pin x,hf.pin y,
    6,le_rfl,by decide,hf.pin m,hf.pin p⟩,rfl,f,rfl⟩

theorem direct_chart (h : direct d) : ∃ C : Pole44.Chart, C.row = 6 := by
  obtain ⟨C,i,_⟩ := direct_source R h
  exact ⟨C,i⟩

/-- The chart keeps the original physical blocks and normalization. -/
theorem reciprocal_source (h : reciprocal d) : 
    ∃ C : Pole44.Chart, C.row = 6 ∧ C.D = Shift.invert R := by
  simp only [reciprocal,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,hτ⟩,ha⟩,hw⟩,hv⟩,hx⟩,hm⟩,hp⟩ := h
  obtain ⟨τ⟩ := R.marked hτ
  obtain ⟨⟨c⟩,⟨a⟩⟩ := R.twice ha
  obtain ⟨w⟩ := R.marked hw
  obtain ⟨v⟩ := R.marked hv
  obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice hx
  obtain ⟨m⟩ := R.marked hm
  obtain ⟨p⟩ := R.marked hp
  exact ⟨⟨_,invert_valid R hz ht,
    Shift.reverse hz ht (by decide) (by decide) τ,
    Shift.reverse hz ht (by decide) (by decide) a,
    Shift.reverse hz ht (by decide) (by decide) c,
    Shift.reverse hz ht (by decide) (by decide) w,
    Shift.reverse hz ht (by decide) (by decide) v,
    Shift.reverse hz ht (by decide) (by decide) x,
    Shift.reverse hz ht (by decide) (by decide) y,
    6,le_rfl,by decide,Shift.reverse hz ht (by decide) (by decide) m,
    Shift.reverse hz ht (by decide) (by decide) p⟩,rfl,rfl⟩

theorem reciprocal_chart (h : reciprocal d) : ∃ C : Pole44.Chart, C.row = 6 := by
  obtain ⟨C,i,_⟩ := reciprocal_source R h
  exact ⟨C,i⟩

end
end SPR.N9.Single
