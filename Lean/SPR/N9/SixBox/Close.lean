import SPR.N9.SixBox.Entry
import SPR.N9.SixBox.Sound

/-!
# Exhaustion of the regular negative chart
-/
namespace SPR.N9.SixBox
noncomputable section

open Normal SPR.General Polynomial

theorem reject {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (hc : d.chart = .negative) : False := by
  obtain ⟨L,_,g⟩ := Residues.Row.extract R hc
  exact impossible (L.point_tests g)

/-- The test covers the entire negative chart, including the self-reversing pattern. -/
def sector : Exclusion where
  test d := d.chart == .negative
  reject := by
    intro K b d R h
    exact reject R (eq_of_beq h)

def exclusion : Exclusion := Middle.exclusion.merge sector

set_option maxHeartbeats 26000000 in
-- The kernel traverses the full exclusion chain before counting the chart.
/-- The original 200 patterns, with all preceding tests and the negative chart removed. -/
theorem count : exclusion.remaining.length = 25 ∧
    (exclusion.remaining.filter (fun d => d.chart == .negative)).length = 0 := by
  decide +kernel

end
end SPR.N9.SixBox
