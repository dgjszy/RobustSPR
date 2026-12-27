import SPR.N9.WindowProof.Iterate
import SPR.N9.WindowCalc.Cover
import SPR.N9.FinalFive.Cases

/-!
# Exclusion of the last positive chart

We exclude the selected regular model, not just its strict-width
subcase. The original criterion retains both actual endpoint families.
-/

namespace SPR.N9.WindowProof

/-- The real invariant and the complete checked cover cannot coexist. -/
theorem no_model (M : Pencil.Face) : False :=
  exclude WindowCalc.covered (LowWindow.physical M)

/-- The limiting positive word 0123355678 cannot occur. -/
theorem regular : ¬ Trim.Realized Limit.last := by
  intro hr
  obtain ⟨M⟩ := hr.model
  exact no_model M

/-- Every failure must be realized on one of the two one-ended families. -/
theorem ends :
    ¬ SPR.General.P 9 ↔ FinalFive.Actual FinalFive.atSingle ∨
      FinalFive.Actual FinalFive.atFree := by
  rw [FinalFive.trichotomy]
  exact or_iff_right regular

/-- Ordered remaining candidates in the original indexing. -/
def remaining := LastSeven.remaining.filter (fun d => decide (d ≠ Limit.last))

theorem criterion : ¬ SPR.General.P 9 ↔ ∃ d ∈ remaining, Trim.Witness d := by
  rw [LastSeven.criterion]
  constructor
  · rintro ⟨d,hd,hw⟩
    refine ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true ?_⟩,hw⟩
    rintro rfl
    exact regular (hw.2 rfl)
  rintro ⟨d,hd,hw⟩
  exact ⟨d,(List.mem_filter.mp hd).1,hw⟩

/-- The four candidates grouped by the selected end. -/
def tail : List (SPR.N9.Chart × List ℕ) :=
  [(.origin,[1,2,2,4,4,5,6,7,7]),
   (.origin,[1,2,2,3,4,5,5,6,7]),
   (.infinity,[1,2,3,3,4,5,6,6,7]),
   (.infinity,[1,1,2,3,4,4,6,6,7])]

set_option maxHeartbeats 48000000 in
/-- Kernel recomputation of the ordered inventory after removing the regular case. -/
theorem witnesses : remaining.map EndPair.Inventory.entry = tail := by decide +kernel

theorem count : remaining.length = 4 := by
  rw [← List.length_map (f := EndPair.Inventory.entry),witnesses]
  decide

end SPR.N9.WindowProof
