import SPR.N8.Tables33.Charts

/-!
# The kernel coefficient test on chart F of the long interval

Each line fixes one exponent of τ. The inner cases exhaust all powers
of the span variable. No sign information is supplied to the checker.
-/

namespace SPR.N8.Tables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineF0 : F.line 0 := by
  intro b hb
  change b < 17 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineF1 : F.line 1 := by
  intro b hb
  change b < 17 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineF2 : F.line 2 := by
  intro b hb
  change b < 17 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineF3 : F.line 3 := by
  intro b hb
  change b < 17 at hb
  interval_cases b <;> decide +kernel

/-- Full bidegree coverage and comparison for chart F. -/
theorem verifiedF : F.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 4 at ha
  interval_cases a
  · exact lineF0
  · exact lineF1
  · exact lineF2
  · exact lineF3

end SPR.N8.Tables33.Panel
