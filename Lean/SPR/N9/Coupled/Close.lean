import SPR.N9.Coupled.Physical
import SPR.N9.Crossing.Inventory

/-!
# The remaining witnesses after the two-pole comparison
-/
namespace SPR.N9.Coupled
noncomputable section

open SPR.General Polynomial Normal

def exclusion := Finish66.exclusion.merge sector
def remaining := Crossing.remaining.filter (fun d => !direct d)

theorem criterion : ¬ SPR.General.P 9 ↔ ∃ d ∈ remaining, Trim.Witness d := by
  rw [Crossing.criterion]
  constructor
  · rintro ⟨d,hd,hw⟩
    refine ⟨d,List.mem_filter.mpr ⟨hd,?_⟩,hw⟩
    obtain ⟨K,f,⟨R⟩⟩ := hw.1
    cases e : direct d with
    | false => rfl
    | true => exact reject R e |>.elim
  rintro ⟨d,hd,hw⟩
  exact ⟨d,(List.mem_filter.mp hd).1,hw⟩

end
end SPR.N9.Coupled
