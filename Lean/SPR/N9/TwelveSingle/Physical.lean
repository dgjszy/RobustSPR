import SPR.N9.TwelveSingle.Quadratic
import SPR.N9.TwoPoles.Physical

/-!
# Simultaneous bounds on the same original chart
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

open SPR.General

/-- Same chart and same gains for the two late costs and the repaired first bound. -/
theorem two_quadratics {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : Single.direct d ∨ Single.reciprocal d) :
    ∃ (M : Chart) (L : Twin.Pair), M.Joint L ∧ M.earlyRatio < 5/8 ∧
      (max 0 M.excess)^2*M.penalty < 4*M.earlyRatio*(M.b-M.τ)^2 := by
  obtain ⟨M,L,j⟩ := joint_of_realization R h
  exact ⟨M,L,j,M.five_eighths j.index,M.upper_budget j.index⟩

end
end SPR.N9.Pole44.Chart
