import SPR.N8.GainTables33.Charts

/-!
# Short gain comparison on region E

At each power of the physical displacement, exhaust the powers of the span.
-/

namespace SPR.N8.GainTables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowE0 : E.line 0 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowE1 : E.line 1 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowE2 : E.line 2 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowE3 : E.line 3 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowE4 : E.line 4 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowE5 : E.line 5 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowE6 : E.line 6 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowE7 : E.line 7 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

/-- All ranges and signs on this region. -/
theorem verifiedE : E.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 8 at ha
  interval_cases a
  · exact rowE0
  · exact rowE1
  · exact rowE2
  · exact rowE3
  · exact rowE4
  · exact rowE5
  · exact rowE6
  · exact rowE7

end SPR.N8.GainTables33.Panel
