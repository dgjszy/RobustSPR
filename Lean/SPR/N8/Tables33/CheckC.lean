import SPR.N8.Tables33.CheckB

/-!
# The kernel coefficient test on chart C of the long interval

Each line fixes one exponent of τ. The inner cases exhaust all powers
of the span variable. No sign information is supplied to the checker.
-/

namespace SPR.N8.Tables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineC0 : C.line 0 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineC1 : C.line 1 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineC2 : C.line 2 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineC3 : C.line 3 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

/-- Full bidegree coverage and comparison for chart C. -/
theorem verifiedC : C.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 4 at ha
  interval_cases a
  · exact lineC0
  · exact lineC1
  · exact lineC2
  · exact lineC3

end SPR.N8.Tables33.Panel
