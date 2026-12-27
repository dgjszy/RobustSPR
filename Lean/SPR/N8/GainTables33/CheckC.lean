import SPR.N8.GainTables33.Charts

/-!
# Short gain comparison on region C

At each power of the physical displacement, exhaust the powers of the span.
-/

namespace SPR.N8.GainTables33.Panel

set_option Elab.async false
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowC0 : C.line 0 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowC1 : C.line 1 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowC2 : C.line 2 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowC3 : C.line 3 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowC4 : C.line 4 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowC5 : C.line 5 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowC6 : C.line 6 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 60000000 in
-- Four exact polynomial tests with three packed indices each.
private theorem rowC7 : C.line 7 := by
  intro b hb
  change b < 4 at hb
  interval_cases b <;> decide +kernel

/-- All ranges and signs on this region. -/
theorem verifiedC : C.Verified := by
  refine ⟨by decide +kernel, ?_⟩
  intro a ha
  change a < 8 at ha
  interval_cases a
  · exact rowC0
  · exact rowC1
  · exact rowC2
  · exact rowC3
  · exact rowC4
  · exact rowC5
  · exact rowC6
  · exact rowC7

end SPR.N8.GainTables33.Panel
