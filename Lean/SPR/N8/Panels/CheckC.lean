import SPR.N8.Panels.CheckB

/-!
# Kernel verification on chart C

Each line fixes the exponent of w and checks all ten coefficients in τ.
The charts are built in sequence to bound the peak size of packed integers.
-/

namespace SPR.N8.Panels.Panel

set_option Elab.async false
set_option maxRecDepth 8000

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineC0 : C.line 0 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineC1 : C.line 1 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineC2 : C.line 2 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineC3 : C.line 3 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineC4 : C.line 4 := by
  intro b hb
  interval_cases b <;> decide +kernel

/-- Both outer degree bounds and every packed comparison on chart C. -/
theorem verifiedC : C.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  interval_cases a
  · exact lineC0
  · exact lineC1
  · exact lineC2
  · exact lineC3
  · exact lineC4

end SPR.N8.Panels.Panel
