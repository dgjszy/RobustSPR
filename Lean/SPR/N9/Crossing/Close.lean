import SPR.N9.Trim.Close

/-!
# Remove the terminal-seven witness by the same reciprocal comparison
-/
namespace SPR.N9.Crossing
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

/-- The bound is taken along the very run furnishing the ceiling model. -/
theorem reject : ¬ Trim.Witness word := by
  intro h
  obtain ⟨K,f,u,hw,he,hu⟩ := h.2 rfl
  have hv := ceiling u hu hw he
  have hx : ∃ M : Model word, Ceiling M :=
    he ▸ (show ∃ M : Model u.d, Ceiling M from ⟨u.model hu hw,hv⟩)
  obtain ⟨M,hM⟩ := hx
  exact EndPair.Chart.impossible ⟨.seven,M,fun _ ↦ hM,by simp⟩

def remaining := Trim.remaining.filter (fun d => decide (d ≠ word))

theorem criterion : ¬ SPR.General.P 9 ↔ ∃ d ∈ remaining, Trim.Witness d := by
  rw [Trim.criterion]
  constructor
  · rintro ⟨d,hd,hw⟩
    refine ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true ?_⟩,hw⟩
    rintro rfl
    exact reject hw
  rintro ⟨d,hd,hw⟩
  exact ⟨d,(List.mem_filter.mp hd).1,hw⟩

end
end SPR.N9.Crossing
