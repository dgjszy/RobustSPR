import SPR.N9.Trim.Select
import SPR.N9.Trim.Marks
import SPR.N9.Limit.Close

/-!
# Every surviving positive chart may now use a full leading pair
-/
namespace SPR.N9.Trim
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {d : Pattern} {x c r : ℝ}

/-- A single selected run supplies all ten rows and the two full quartics.
The word is selected globally and can differ from the word we started with. -/
def Realized (d : Pattern) : Prop :=
  ∃ (J : Box 9) (g : ℝ[X]) (u : Run J g), (∀ j, J.lower j < J.upper j) ∧ u.d = d ∧ u.Wide

theorem Realized.model (h : Realized d) : Nonempty (Model d) := by
  obtain ⟨J,g,u,hw,rfl,hu⟩ := h
  exact ⟨u.model hu hw⟩

theorem Realized.physical (h : Realized d) : Physical d := by
  obtain ⟨J,g,u,_,rfl,_⟩ := h
  exact u.physical

theorem Realized.member (h : Realized d) : d ∈ Finish66.remaining := by
  obtain ⟨J,g,u,hw,rfl,hu⟩ := h
  refine List.mem_filter.mpr ⟨u.mem _,decide_eq_true ?_⟩
  intro he
  apply EndPair.reject
  rw [← he]
  exact ⟨u.physical,fun _ ↦ ⟨u.model hu hw⟩⟩

end
end SPR.N9.Trim
