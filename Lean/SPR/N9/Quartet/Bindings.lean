import SPR.N9.Quartet.InnerPin

/-!
# Apply the open-band restriction in the two physical orientations
-/
namespace SPR.N9.Quartet
noncomputable section

open Polynomial Bands Normal SPR.General

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
include R

theorem direct_band (hz : d.chart.zero = false) (ht : d.chart.top = false)
    (h₀ : d.marked 0 true) (h₃ : d.twice 3) (h₄ : d.twice 4)
    (h₆ : d.marked 6 true) (h₈ : d.marked 8 false) (q : Mark R 6 false) :
    (raw R).z true false 2 < q.x ∧ q.x < (raw R).z true true 2 := by
  obtain ⟨t⟩ := R.marked h₀
  obtain ⟨⟨u⟩,⟨v⟩⟩ := R.twice h₃
  obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice h₄
  obtain ⟨p⟩ := R.marked h₆
  obtain ⟨w⟩ := R.marked h₈
  let C : Strip (raw R) := ⟨raw_valid R hz ht,rawPin ht t,rawPin ht u,rawPin ht v,
    rawPin ht x,rawPin ht y,rawPin ht p,rawPin ht w⟩
  exact C.inside (rawPin ht q)

theorem reverse_band (hz : d.chart.zero = false) (ht : d.chart.top = false)
    (h₈ : d.marked 8 false) (h₅ : d.twice 5) (h₄ : d.twice 4)
    (h₂ : d.marked 2 false) (h₀ : d.marked 0 true) (q : Mark R 2 true) :
    (raw R).flip.z true false 2 < q.x⁻¹ ∧ q.x⁻¹ < (raw R).flip.z true true 2 := by
  have V := raw_valid R hz ht
  obtain ⟨t⟩ := R.marked h₈
  obtain ⟨⟨v⟩,⟨u⟩⟩ := R.twice h₅
  obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice h₄
  obtain ⟨p⟩ := R.marked h₂
  obtain ⟨w⟩ := R.marked h₀
  let C : Strip (raw R).flip := ⟨V.flip,
    Pin.reverse V (by decide) (by decide) (rawPin ht t),
    Pin.reverse V (by decide) (by decide) (rawPin ht u),
    Pin.reverse V (by decide) (by decide) (rawPin ht v),
    Pin.reverse V (by decide) (by decide) (rawPin ht x),
    Pin.reverse V (by decide) (by decide) (rawPin ht y),
    Pin.reverse V (by decide) (by decide) (rawPin ht p),
    Pin.reverse V (by decide) (by decide) (rawPin ht w)⟩
  exact C.inside (Pin.reverse V (by decide) (by decide) (rawPin ht q))

end
end SPR.N9.Quartet
