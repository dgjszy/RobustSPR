import SPR.N8.Remaining

/-!
# Exact lists for the residual octic problem

A pair (p,q) is interpreted by PhaseChart.cell in its own chart.
These equalities check the identities, not only the sizes, of all
remaining cut pairs against the filters proved from physical rows.
-/

namespace SPR.N8

open SPR.General

/-- Negative-first cuts for the strict-box alternative. -/
def negativeCuts : List (ℕ × ℕ) :=
  [(0,3),(0,9),(1,5),(1,6),(1,7),(1,8),(1,9),(2,5),(2,6),(2,7),(2,8),(2,9),
    (3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(5,8),(6,8),(7,8),(9,9)]

/-- Infinity-end cuts in the original, non-reversed chart. -/
def infinityCuts : List (ℕ × ℕ) := [(1,4),(4,7)]

/-- Positive-first cuts on actual repeated layers only. -/
def repeatedCuts : List (ℕ × ℕ) :=
  [(0,0),(0,8),(0,9),(1,2),(1,3),(1,4),(1,8),(2,6),(2,7),(2,8),(3,6),
    (3,7),(3,8),(4,6),(4,7),(4,8),(6,9)]

set_option maxHeartbeats 6000000 in
-- Recompute the path and word filters through the last local exclusion.
theorem exact_lists : Origin.finite .negative = negativeCuts ∧
    Origin.finite .infinity = infinityCuts ∧ Third.repeated = repeatedCuts := by
  decide +kernel

theorem FiniteBranch.cuts {K : Box 8} {W : Witness K} (h : FiniteBranch W) :
    (W.chart = .negative ∧ W.cuts ∈ negativeCuts) ∨
    (W.chart = .infinity ∧ W.cuts ∈ infinityCuts) := by
  obtain ⟨he|he,hm⟩ := h
  · rw [he,exact_lists.1] at hm
    exact Or.inl ⟨he,hm⟩
  · rw [he,exact_lists.2.1] at hm
    exact Or.inr ⟨he,hm⟩

theorem Shift.Run.BoundaryBranch.cuts {K : Box 8} {u : Shift.Run K}
    (h : u.BoundaryBranch) : u.cuts ∈ repeatedCuts := by
  rw [← exact_lists.2.2]
  exact h.repeated

end SPR.N8
