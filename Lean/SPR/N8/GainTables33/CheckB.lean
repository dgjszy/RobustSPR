import SPR.N8.GainTables33.Charts

/-!
# Short gain comparison on region B

At each power of the physical displacement, exhaust the powers of the span.
-/

namespace SPR.N8.GainTables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowB0 : B.line 0 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowB1 : B.line 1 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowB2 : B.line 2 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowB3 : B.line 3 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowB4 : B.line 4 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowB5 : B.line 5 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowB6 : B.line 6 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowB7 : B.line 7 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

/-- All ranges and signs on this region. -/
theorem verifiedB : B.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 8 at ha
  interval_cases a
  · exact rowB0
  · exact rowB1
  · exact rowB2
  · exact rowB3
  · exact rowB4
  · exact rowB5
  · exact rowB6
  · exact rowB7

end SPR.N8.GainTables33.Panel
