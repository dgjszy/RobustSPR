import SPR.N8.Panels.CheckE

/-!
# Kernel verification on chart F

Each line fixes the exponent of w and checks all ten coefficients in τ.
The charts are built in sequence to bound the peak size of packed integers.
-/

namespace SPR.N8.Panels.Panel

set_option Elab.async false
set_option maxRecDepth 8000

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineF0 : F.line 0 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineF1 : F.line 1 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineF2 : F.line 2 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineF3 : F.line 3 := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- Each line verifies ten packed products and all their digit masks.
private theorem lineF4 : F.line 4 := by
  intro b hb
  interval_cases b <;> decide +kernel

/-- Both outer degree bounds and every packed comparison on chart F. -/
theorem verifiedF : F.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  interval_cases a
  · exact lineF0
  · exact lineF1
  · exact lineF2
  · exact lineF3
  · exact lineF4

end SPR.N8.Panels.Panel
