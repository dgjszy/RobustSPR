import SPR.N8.GainTables33.Charts

/-!
# Short gain comparison on region D

At each power of the physical displacement, exhaust the powers of the span.
-/

namespace SPR.N8.GainTables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowD0 : D.line 0 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowD1 : D.line 1 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowD2 : D.line 2 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowD3 : D.line 3 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowD4 : D.line 4 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowD5 : D.line 5 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowD6 : D.line 6 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowD7 : D.line 7 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

/-- All ranges and signs on this region. -/
theorem verifiedD : D.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 8 at ha
  interval_cases a
  · exact rowD0
  · exact rowD1
  · exact rowD2
  · exact rowD3
  · exact rowD4
  · exact rowD5
  · exact rowD6
  · exact rowD7

end SPR.N8.GainTables33.Panel
