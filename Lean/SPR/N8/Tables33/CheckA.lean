import SPR.N8.Tables33.Charts

/-!
# The kernel coefficient test on chart A of the long interval

Each line fixes one exponent of τ. The inner cases exhaust all powers
of the span variable. No sign information is supplied to the checker.
-/

namespace SPR.N8.Tables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineA0 : A.line 0 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineA1 : A.line 1 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineA2 : A.line 2 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineA3 : A.line 3 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

/-- Full bidegree coverage and comparison for chart A. -/
theorem verifiedA : A.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 4 at ha
  interval_cases a
  · exact lineA0
  · exact lineA1
  · exact lineA2
  · exact lineA3

end SPR.N8.Tables33.Panel
