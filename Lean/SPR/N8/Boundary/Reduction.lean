import SPR.N8.Boundary.Exclusions

/-!
# Reduction of the original octic problem to actual witnesses and runs

The alternatives concern existence of a failure anywhere among the
independent boxes. In the first alternative the witness need not come from
the original midpoint contraction. In the second the repeated cut pair
need not be the pair of the starting witness.
-/

namespace SPR.N8

open Filter SPR.General FullPaths
open scoped Topology

/-- The surviving alternatives after translation. The finite list concerns
the three nonpositive-first or endpoint charts. The positive chart uses
the reduced list of repeated words and all conclusions of the full paths. -/
theorem failure_boundary_alternative (hf : ¬ RobustSPRStatement) :
    (∃ K : Box 8, ∃ w : Witness K, w.chart ≠ .positive ∧ w.cuts ∈ w.chart.survivors) ∨
    (∃ K : Box 8, ∃ u : Shift.Run K, u.cuts ∈ Shift.Run.remaining ∧
      (u.cuts ∈ initial → 0 < u.top ∧ Tendsto (fun i ↦ (u.s i).node) atTop (𝓝 0)) ∧
      (u.cuts ∈ long → 0 < u.top)) := by
  obtain ⟨K,⟨w⟩⟩ := Witness.of_failure hf
  by_cases h : w.chart = .positive
  · rcases Shift.Run.select w h with ⟨s,_,hs⟩ | ⟨u,_⟩
    · exact Or.inl ⟨_,s.witness,hs,s.witness.survives⟩
    · exact Or.inr ⟨K,u,u.mem_remaining,u.initial_limit,u.long_limit⟩
  · exact Or.inl ⟨K,w,h,w.survives⟩

end SPR.N8
