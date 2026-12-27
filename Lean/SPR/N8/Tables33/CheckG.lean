import SPR.N8.Tables33.Charts

/-!
# The kernel coefficient test on chart G of the long interval

Each line fixes one exponent of τ. The inner cases exhaust all powers
of the span variable. No sign information is supplied to the checker.
-/

namespace SPR.N8.Tables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineG0 : G.line 0 := by
  intro b hb
  change b < 6 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineG1 : G.line 1 := by
  intro b hb
  change b < 6 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineG2 : G.line 2 := by
  intro b hb
  change b < 6 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineG3 : G.line 3 := by
  intro b hb
  change b < 6 at hb
  interval_cases b <;> decide +kernel

/-- Full bidegree coverage and comparison for chart G. -/
theorem verifiedG : G.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 4 at ha
  interval_cases a
  · exact lineG0
  · exact lineG1
  · exact lineG2
  · exact lineG3

end SPR.N8.Tables33.Panel
