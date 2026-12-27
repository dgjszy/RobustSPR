import SPR.N9.Gateway.Physical
import SPR.N9.Delayed.Close

/-!
# Three further layouts from a common four-window lemma
-/
namespace SPR.N9.Gateway
noncomputable section

open Normal

def sector : Exclusion where
  test d := direct d || reciprocal d || regular d
  reject := by
    intro K b d R h
    exact reject_all R h

def exclusion : Exclusion := Delayed.exclusion.merge sector

set_option maxHeartbeats 36000000 in
-- Recompute all earlier tests, including the chart-sensitive reversals.
/-- Unresolved cases in the complete initial classification. -/
theorem count : exclusion.remaining.length = 14 := by
  decide +kernel

end
end SPR.N9.Gateway
