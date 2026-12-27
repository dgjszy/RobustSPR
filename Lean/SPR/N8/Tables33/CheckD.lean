import SPR.N8.Tables33.CheckC

/-!
# The kernel coefficient test on chart D of the long interval

Each line fixes one exponent of τ. The inner cases exhaust all powers
of the span variable. No sign information is supplied to the checker.
-/

namespace SPR.N8.Tables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineD0 : D.line 0 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineD1 : D.line 1 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineD2 : D.line 2 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineD3 : D.line 3 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

/-- Full bidegree coverage and comparison for chart D. -/
theorem verifiedD : D.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 4 at ha
  interval_cases a
  · exact lineD0
  · exact lineD1
  · exact lineD2
  · exact lineD3

end SPR.N8.Tables33.Panel
