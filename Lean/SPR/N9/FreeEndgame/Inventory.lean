import SPR.N9.FreeEndgame.Exclude

/-!
# The final obstruction list in the original endpoint coordinates
-/

noncomputable section
namespace SPR.N9.FreeEndgame

/-- Remove only the two orientations whose actual charts were excluded. -/
def remaining := SingleLate.remaining.filter fun d => !(FreePin.direct d || FreePin.reciprocal d)

/-- Removing these entries preserves the exact obstruction criterion. -/
theorem criterion : ¬ SPR.General.P 9 ↔ ∃ d ∈ remaining, Trim.Witness d := by
  rw [SingleLate.criterion]
  constructor
  · rintro ⟨d,hd,hw⟩
    refine ⟨d,List.mem_filter.mpr ⟨hd,?_⟩,hw⟩
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff]
    exact ⟨Bool.eq_false_iff.mpr fun h => impossible (Or.inl h) hw.1,
      Bool.eq_false_iff.mpr fun h => impossible (Or.inr h) hw.1⟩
  rintro ⟨d,hd,hw⟩
  exact ⟨d,(List.mem_filter.mp hd).1,hw⟩

set_option maxHeartbeats 48000000 in
/-- Recompute the complete remainder, including both endpoint directions. -/
theorem empty : remaining = [] := by
  apply List.eq_nil_of_length_eq_zero
  decide +kernel

theorem count : remaining.length = 0 := by rw [empty]; rfl


end SPR.N9.FreeEndgame
end
