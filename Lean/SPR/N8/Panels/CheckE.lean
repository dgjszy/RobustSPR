import SPR.N8.Panels.CheckD

/-!
# Kernel verification on chart E

Each line fixes the exponent of w and checks all ten coefficients in τ.
The charts are built in sequence to bound the peak size of packed integers.
-/

namespace SPR.N8.Panels.Panel

set_option Elab.async false
set_option maxRecDepth 8000

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineE0 : E.line 0 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineE1 : E.line 1 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineE2 : E.line 2 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineE3 : E.line 3 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineE4 : E.line 4 := by
  intro b hb
  interval_cases b <;> decide +kernel

/-- Both outer degree bounds and every packed comparison on chart E. -/
theorem verifiedE : E.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  interval_cases a
  · exact lineE0
  · exact lineE1
  · exact lineE2
  · exact lineE3
  · exact lineE4

end SPR.N8.Panels.Panel
