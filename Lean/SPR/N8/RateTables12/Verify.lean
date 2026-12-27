import SPR.N8.RateTables12.Criteria

/-!
# Nonnegative coefficients after the six changes of variables
-/

namespace SPR.N8.RateTables12

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


set_option maxRecDepth 16000
-- The six axes are evaluated in exact radix arithmetic. The two outer
-- powers are checked by a finite list traversal for each chart.
set_option maxHeartbeats 60000000 in
-- Verify every coefficient slice of the six charts.
theorem all_checked (p : Chart) : check5 p.table = true := by
  cases p <;> decide +kernel

theorem table_nonneg (p : Chart) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ value x p.table := check5_spec (all_checked p) x hx

end
end SPR.N8.RateTables12
