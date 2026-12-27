import SPR.N9.TwinSlide.Inventory
import SPR.N9.Test667.Live
import SPR.N9.Test667.Coverage

/-!
# No limiting representative for the 0113345667 chart

The pole comparison uses its positive orientation. No physical
exclusion of a reversed chart is assumed.
-/
namespace SPR.N9.LastSeven

/-- The numerical tree is checked for every real panel. -/
theorem impossible (D : Panel) : False :=
  Test667.complete (Test667.Fits D)
    ⟨fun h ↦ h.live,fun h ↦ h.cut⟩ (Test667.start D)

/-- The first divided contact can occur at zero. -/
theorem reject : ¬ Trim.Witness word := by
  intro h
  obtain ⟨M⟩ := h.model rfl
  exact impossible (Face.panel M)
def remaining := TwinSlide.remaining.filter (fun d => decide (d ≠ word))

theorem criterion : ¬ SPR.General.P 9 ↔ ∃ d ∈ remaining, Trim.Witness d := by
  rw [TwinSlide.criterion]
  constructor
  · rintro ⟨d,hd,hw⟩
    refine ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true ?_⟩,hw⟩
    rintro rfl
    exact reject hw
  rintro ⟨d,hd,hw⟩
  exact ⟨d,(List.mem_filter.mp hd).1,hw⟩

end SPR.N9.LastSeven
