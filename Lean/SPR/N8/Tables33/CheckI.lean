import SPR.N8.Tables33.CheckH

/-!
# The kernel coefficient test on chart I of the long interval

Each line fixes one exponent of τ. The inner cases exhaust all powers
of the span variable. No sign information is supplied to the checker.
-/

namespace SPR.N8.Tables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineI0 : I.line 0 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineI1 : I.line 1 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineI2 : I.line 2 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineI3 : I.line 3 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineI4 : I.line 4 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineI5 : I.line 5 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

/-- Full bidegree coverage and comparison for chart I. -/
theorem verifiedI : I.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 6 at ha
  interval_cases a
  · exact lineI0
  · exact lineI1
  · exact lineI2
  · exact lineI3
  · exact lineI4
  · exact lineI5

end SPR.N8.Tables33.Panel
