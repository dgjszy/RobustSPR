import SPR.N9.BothValues.Inner
import SPR.N9.FifthBox.Close
import SPR.N9.EndPair.Close

/-!
# Removing the two skipped-second-band patterns from the exact criterion
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)

open FifthBox

open SPR.General

/-- The lower comparison and the opposite-angle comparison are incompatible. -/
theorem impossible : IsEmpty Layout := by
  constructor
  intro c
  obtain ⟨p,q,z,m⟩ := chart c
  exact Point.impossible m.reading.valid

theorem reject {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : Relocate.direct d ∨ Relocate.reciprocal d) : False := by
  obtain ⟨c⟩ := h.elim (Relocate.direct_chart R) (Relocate.reciprocal_chart R)
  exact impossible.false c

def sector : Exclusion where
  test d := Relocate.direct d || Relocate.reciprocal d
  reject := by
    intro K b d R h
    exact reject R (Bool.or_eq_true_iff.mp h)

def exclusion : Exclusion := Gateway.exclusion.merge sector

/-- Filter the earlier witness-only exclusion *after* limit selection. -/
def remaining := exclusion.remaining.filter (fun d => decide (d ≠ EndPair.word))

theorem criterion : ¬ SPR.General.P 9 ↔ ∃ d ∈ remaining, Limit.Witness d := by
  rw [Limit.criterion exclusion]
  constructor
  · rintro ⟨d,hd,hw⟩
    refine ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true ?_⟩,hw⟩
    rintro rfl
    exact EndPair.reject hw
  rintro ⟨d,hd,hw⟩
  exact ⟨d,(List.mem_filter.mp hd).1,hw⟩

end
end SPR.N9.BothValues
