import SPR.N8.Panels.Charts

/-!
# Kernel verification on chart A

Each line fixes the exponent of w and checks all ten coefficients in τ.
The charts are built in sequence to bound the peak size of packed integers.
-/

namespace SPR.N8.Panels.Panel

set_option Elab.async false
set_option maxRecDepth 8000

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineA0 : A.line 0 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineA1 : A.line 1 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineA2 : A.line 2 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineA3 : A.line 3 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineA4 : A.line 4 := by
  intro b hb
  interval_cases b <;> decide +kernel

/-- Both outer degree bounds and every packed comparison on chart A. -/
theorem verifiedA : A.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  interval_cases a
  · exact lineA0
  · exact lineA1
  · exact lineA2
  · exact lineA3
  · exact lineA4

end SPR.N8.Panels.Panel
