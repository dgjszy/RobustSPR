import SPR.N8.Panels.CheckA

/-!
# Kernel verification on chart B

Each line fixes the exponent of w and checks all ten coefficients in τ.
The charts are built in sequence to bound the peak size of packed integers.
-/

namespace SPR.N8.Panels.Panel

set_option Elab.async false
set_option maxRecDepth 8000

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineB0 : B.line 0 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineB1 : B.line 1 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineB2 : B.line 2 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineB3 : B.line 3 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineB4 : B.line 4 := by
  intro b hb
  interval_cases b <;> decide +kernel

/-- Both outer degree bounds and every packed comparison on chart B. -/
theorem verifiedB : B.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  interval_cases a
  · exact lineB0
  · exact lineB1
  · exact lineB2
  · exact lineB3
  · exact lineB4

end SPR.N8.Panels.Panel
