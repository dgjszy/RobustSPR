import SPR.N9.Finish66.Impossible
import SPR.N9.Quartet.Bindings

/-!
# Actual direct and reversed readings of the eight marked rows
-/
namespace SPR.N9.Finish66
noncomputable section

open Normal Quartet

def direct : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 0 true && d.twice 3 &&
    d.twice 4 && d.twice 6 && d.marked 8 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,h₀⟩,h₃⟩,h₄⟩,h₆⟩,h₈⟩ := h
    obtain ⟨t⟩ := R.marked h₀
    obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h₃
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h₄
    obtain ⟨⟨m⟩,⟨p⟩⟩ := R.twice h₆
    obtain ⟨w⟩ := R.marked h₈
    let C : Strip (Normal.raw R) := ⟨raw_valid R hz ht,rawPin ht t,rawPin ht u,rawPin ht v,
      rawPin ht x,rawPin ht y,rawPin ht p,rawPin ht w⟩
    exact strip C (rawPin ht m)

def reciprocal : Exclusion where
  test d := !d.chart.zero && !d.chart.top && d.marked 8 false && d.twice 5 &&
    d.twice 4 && d.twice 2 && d.marked 0 true
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,h₈⟩,h₅⟩,h₄⟩,h₂⟩,h₀⟩ := h
    have hv := raw_valid R hz ht
    obtain ⟨t⟩ := R.marked h₈
    obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice h₅
    obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice h₄
    obtain ⟨⟨p⟩,⟨m⟩⟩ := R.twice h₂
    obtain ⟨w⟩ := R.marked h₀
    let C : Strip (Normal.raw R).flip := ⟨hv.flip,
      Pin.reverse hv (by decide) (by decide) (rawPin ht t),
      Pin.reverse hv (by decide) (by decide) (rawPin ht u),
      Pin.reverse hv (by decide) (by decide) (rawPin ht v),
      Pin.reverse hv (by decide) (by decide) (rawPin ht x),
      Pin.reverse hv (by decide) (by decide) (rawPin ht y),
      Pin.reverse hv (by decide) (by decide) (rawPin ht p),
      Pin.reverse hv (by decide) (by decide) (rawPin ht w)⟩
    exact strip C (Pin.reverse hv (by decide) (by decide) (rawPin ht m))

end
end SPR.N9.Finish66
