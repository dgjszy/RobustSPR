import SPR.N9.Across45.Ceiling

/-!
# The same eight physical contacts in three regular words
-/
namespace SPR.N9.Across45
noncomputable section

open Normal Polynomial SPR.General

variable {K : Box 9} {f : ℝ[X]} {d : Pattern}

def direct (d : Pattern) : Bool :=
  !d.chart.zero && !d.chart.top && d.twice 2 && d.twice 3 &&
    d.marked 4 false && d.marked 5 true && d.twice 6

def reciprocal (d : Pattern) : Bool :=
  !d.chart.zero && !d.chart.top && d.twice 6 && d.twice 5 &&
    d.marked 4 true && d.marked 3 false && d.twice 2

theorem direct_layout (R : Realization K f d) (h : direct d) :
    ∃ L : Layout, L.D = Normal.raw R := by
  simp only [direct,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  obtain ⟨⟨a⟩,⟨b⟩⟩ := R.twice h₂
  obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h₃
  obtain ⟨x⟩ := R.marked h₄
  obtain ⟨y⟩ := R.marked h₅
  obtain ⟨⟨m⟩,⟨p⟩⟩ := R.twice h₆
  exact ⟨⟨_,raw_valid R hz ht,rawPin ht a,rawPin ht b,rawPin ht u,rawPin ht v,
    rawPin ht x,rawPin ht y,rawPin ht m,rawPin ht p⟩,rfl⟩

theorem reciprocal_layout (R : Realization K f d) (h : reciprocal d) :
    ∃ L : Layout, L.D = (Normal.raw R).flip := by
  simp only [reciprocal,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,h₆⟩,h₅⟩,h₄⟩,h₃⟩,h₂⟩ := h
  obtain ⟨⟨b⟩,⟨a⟩⟩ := R.twice h₆
  obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice h₅
  obtain ⟨x⟩ := R.marked h₄
  obtain ⟨y⟩ := R.marked h₃
  obtain ⟨⟨p⟩,⟨m⟩⟩ := R.twice h₂
  have hv := raw_valid R hz ht
  exact ⟨⟨_,hv.flip,
    Pin.reverse hv (by decide) (by decide) (rawPin ht a),
    Pin.reverse hv (by decide) (by decide) (rawPin ht b),
    Pin.reverse hv (by decide) (by decide) (rawPin ht u),
    Pin.reverse hv (by decide) (by decide) (rawPin ht v),
    Pin.reverse hv (by decide) (by decide) (rawPin ht x),
    Pin.reverse hv (by decide) (by decide) (rawPin ht y),
    Pin.reverse hv (by decide) (by decide) (rawPin ht m),
    Pin.reverse hv (by decide) (by decide) (rawPin ht p)⟩,rfl⟩

end
end SPR.N9.Across45
