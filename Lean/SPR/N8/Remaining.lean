import SPR.N8.Faces.Subbox
import SPR.N8.Packet.Widths
import SPR.N8.Recovery.Common
import SPR.N8.Boundary.Reduction

/-!
# The remaining octic failure alternatives

The first alternative consists of actual finite witnesses with a
negative first height or a selected infinity. The second consists of
a repeated positive word with a genuine compact boundary certificate.
No claim is made that any one of the remaining words is realizable.
-/

namespace SPR.N8

open Polynomial SPR.General

noncomputable section

variable {K : Box 8}

/-- The actual negative-first or infinity witness, with the endpoint exclusions applied. -/
def FiniteBranch (W : Witness K) : Prop :=
  (W.chart = .negative ∨ W.chart = .infinity) ∧ W.cuts ∈ Origin.finite W.chart

theorem Witness.finite_branch (W : Witness K) (h : W.chart ≠ .positive) : FiniteBranch W := by
  refine ⟨?_,W.mem_origin⟩
  have ho := W.offset_zero
  cases hc : W.chart <;> rw [hc] at ho
  · exact (h hc).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · contradiction
  · contradiction

namespace Shift.Run

variable {u : Shift.Run K}

/-- The compact track itself yields a finite physical grid whenever
the eighth coefficient is retained. -/
theorem Track.grid (g : u.Track) (ht : 0 < u.top) : Nonempty u.Grid := by
  refine ⟨⟨g.x,fun j ↦ g.physical ?_⟩⟩
  exact (g.mem j).2.lt_of_ne fun h ↦ ht.ne' (g.tail h).1

/-- Exact consequences on the same selected sequence, with no requirement
on the cuts of the starting witness. -/
structure BoundaryBranch (u : Shift.Run K) : Prop where
  repeated : u.cuts ∈ Third.repeated
  compact : Nonempty u.Track
  saturated_ends : u.cuts ∈ saturated → 0 < u.P.eval 0 ∧ 0 < u.top
  physical : 0 < u.top → Nonempty u.Grid
  initial : u.cuts ∈ FullPaths.initial → ∀ g : u.Grid, g.x 0 = 0

theorem boundary_branch (g : u.Track) : u.BoundaryBranch :=
  ⟨u.mem_third,⟨g⟩,u.both_ends,g.grid,fun h d ↦ d.at_origin h⟩

end Shift.Run

/-- Failure of the original octic proposition forces one of the two
families still requiring local exclusions. There is no fixed-width,
genericity or demand for a stable box at the limiting shift. -/
theorem failure_reduction (hf : ¬ P 8) :
    (∃ K : Box 8, ∃ W : Witness K, FiniteBranch W) ∨
    (∃ K : Box 8, ∃ u : Shift.Run K, u.BoundaryBranch) := by
  rcases failure_boundary_alternative hf with ⟨J,W,h,_⟩ | ⟨J,u,_⟩
  · exact Or.inl ⟨J,W,W.finite_branch h⟩
  · obtain ⟨φ,h,⟨g⟩⟩ := u.select_track
    exact Or.inr ⟨J,u.subrun h,Shift.Run.boundary_branch g⟩

end
end SPR.N8
