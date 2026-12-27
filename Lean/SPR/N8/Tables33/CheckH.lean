import SPR.N8.Tables33.CheckG

/-!
# The kernel coefficient test on chart H of the long interval

Each line fixes one exponent of τ. The inner cases exhaust all powers
of the span variable. No sign information is supplied to the checker.
-/

namespace SPR.N8.Tables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineH0 : H.line 0 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineH1 : H.line 1 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineH2 : H.line 2 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineH3 : H.line 3 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineH4 : H.line 4 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Check all digit positions for one power of the translation parameter.
private theorem lineH5 : H.line 5 := by
  intro b hb
  change b < 8 at hb
  interval_cases b <;> decide +kernel

/-- Full bidegree coverage and comparison for chart H. -/
theorem verifiedH : H.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 6 at ha
  interval_cases a
  · exact lineH0
  · exact lineH1
  · exact lineH2
  · exact lineH3
  · exact lineH4
  · exact lineH5

end SPR.N8.Tables33.Panel
