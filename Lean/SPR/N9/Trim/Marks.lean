import SPR.N9.Finish66.Inventory
import SPR.N9.Splice.Two

/-!
# The remaining physical list forces both price pins
-/
namespace SPR.N9.Trim
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {d : Pattern} {x c r : ℝ}

private def required (p : SPR.N9.Chart × List ℕ) : Bool :=
  p.1 != .positive ||
    (p.2[0]? == some 0 && choice false (p.2[1]?.getD 0) &&
      choice false (p.2[2]?.getD 0))

private theorem checked :
    (Finish66.exclusion.remaining.map EndPair.Inventory.entry).all required = true := by
  rw [Finish66.Inventory.physical]
  decide

theorem marked (u : Run K b) : u.d.cell 0 = 0 ∧ Splice.Pins u := by
  have h := List.all_eq_true.mp checked _ (List.mem_map_of_mem
    (f := EndPair.Inventory.entry) (u.mem Finish66.exclusion))
  have he : u.d.word = (List.range 10).map u.d.cell := by
    rw [Pattern.word,u.positive]
    rfl
  simp only [required,EndPair.Inventory.entry,u.positive,he] at h
  change (false || (decide (u.d.cell 0 = 0) && u.ec 1 && u.ec 2)) = true at h
  simpa [Splice.Pins,and_assoc] using h

end
end SPR.N9.Trim
