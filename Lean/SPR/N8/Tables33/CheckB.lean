import SPR.N8.Tables33.CheckA

/-!
# The kernel coefficient test on chart B of the long interval

Each line fixes one exponent of τ. The inner cases exhaust all powers
of the span variable. No sign information is supplied to the checker.
-/

namespace SPR.N8.Tables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineB0 : B.line 0 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineB1 : B.line 1 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineB2 : B.line 2 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineB3 : B.line 3 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

/-- Full bidegree coverage and comparison for chart B. -/
theorem verifiedB : B.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 4 at ha
  interval_cases a
  · exact lineB0
  · exact lineB1
  · exact lineB2
  · exact lineB3

end SPR.N8.Tables33.Panel
