import SPR.N8.GainTables33.Charts

/-!
# Short gain comparison on region A

At each power of the physical displacement, exhaust the powers of the span.
-/

namespace SPR.N8.GainTables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowA0 : A.line 0 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowA1 : A.line 1 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowA2 : A.line 2 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowA3 : A.line 3 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowA4 : A.line 4 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowA5 : A.line 5 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowA6 : A.line 6 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowA7 : A.line 7 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

/-- All ranges and signs on this region. -/
theorem verifiedA : A.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 8 at ha
  interval_cases a
  · exact rowA0
  · exact rowA1
  · exact rowA2
  · exact rowA3
  · exact rowA4
  · exact rowA5
  · exact rowA6
  · exact rowA7

end SPR.N8.GainTables33.Panel
