import SPR.N8.Tables33.CheckD

/-!
# The kernel coefficient test on chart E of the long interval

Each line fixes one exponent of τ. The inner cases exhaust all powers
of the span variable. No sign information is supplied to the checker.
-/

namespace SPR.N8.Tables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineE0 : E.line 0 := by
  intro b hb
  change b < 22 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineE1 : E.line 1 := by
  intro b hb
  change b < 22 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineE2 : E.line 2 := by
  intro b hb
  change b < 22 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineE3 : E.line 3 := by
  intro b hb
  change b < 22 at hb
  interval_cases b <;> decide +kernel

/-- Full bidegree coverage and comparison for chart E. -/
theorem verifiedE : E.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 4 at ha
  interval_cases a
  · exact lineE0
  · exact lineE1
  · exact lineE2
  · exact lineE3

end SPR.N8.Tables33.Panel
