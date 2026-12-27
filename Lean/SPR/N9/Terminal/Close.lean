import SPR.N9.Terminal.Extract
import SPR.N9.Terminal.Contradiction
import SPR.N9.Pane.Close

/-!
# Eliminating the two terminal single-end charts
-/
namespace SPR.N9.Terminal
noncomputable section

open SPR.General Polynomial Normal

/-- Covers both actual lists of marks before and after zero cancellation. -/
theorem reject {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : (direct d || reciprocal d) = true) : False := by
  rcases Bool.or_eq_true_iff.mp h with hl | hr
  · exact (direct_chart R hl).elim Chart.impossible
  · exact (reciprocal_chart R hr).elim Chart.impossible

def sector : Exclusion where
  test d := direct d || reciprocal d
  reject := by
    intro K b d R h
    exact reject R h

def exclusion : Exclusion := Pane.exclusion.merge sector

set_option maxHeartbeats 26000000 in
/-- All earlier tests are included in the check. -/
theorem count : exclusion.remaining.length = 21 := by
  decide +kernel

end
end SPR.N9.Terminal
