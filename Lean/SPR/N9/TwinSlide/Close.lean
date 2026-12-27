import SPR.N9.Coupled.Inventory
import SPR.N9.TwinSlide.Reach

/-!
# Remove the final 22334566 reciprocal witness by the same reciprocal comparison
-/
namespace SPR.N9.TwinSlide
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

/-- The bound is taken along the very run furnishing the ceiling model. -/
theorem reject : ¬ Trim.Witness word := by
  intro h
  obtain ⟨K,f,u,hw,he,hu⟩ := h.2 rfl
  exact impossible u hu hw he

def remaining := Coupled.remaining.filter (fun d => decide (d ≠ word))

theorem criterion : ¬ SPR.General.P 9 ↔ ∃ d ∈ remaining, Trim.Witness d := by
  rw [Coupled.criterion]
  constructor
  · rintro ⟨d,hd,hw⟩
    refine ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true ?_⟩,hw⟩
    rintro rfl
    exact reject hw
  rintro ⟨d,hd,hw⟩
  exact ⟨d,(List.mem_filter.mp hd).1,hw⟩

end
end SPR.N9.TwinSlide
