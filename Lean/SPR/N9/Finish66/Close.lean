import SPR.N9.Finish66.Readings
import SPR.N9.BothValues.Inventory

/-!
# The remaining exact criterion after both readings of the two sixth-band contacts
-/
namespace SPR.N9.Finish66
noncomputable section

open Normal Quartet

def exclusion : Exclusion := (BothValues.exclusion.merge direct).merge reciprocal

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
end SPR.N9.Finish66
