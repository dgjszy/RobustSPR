import SPR.N9.Words.Table

/-!
# Kernel-checked size of the initial table

Only the natural-number and Boolean definitions of the cut table are
evaluated. The mathematical proof that all obstructions occur in this
table is independent of the counts.
-/

namespace SPR.N9

set_option maxHeartbeats 4000000 in
-- Reduce the five root counts and four corner counts for every candidate.
theorem positive_count : Chart.positive.table.length = 91 := by decide +kernel

set_option maxHeartbeats 4000000 in
-- Reduce the five root counts and four corner counts for every candidate.
theorem negative_count : Chart.negative.table.length = 29 := by decide +kernel

set_option maxHeartbeats 4000000 in
-- Reduce the five root counts and four corner counts for every candidate.
theorem origin_count : Chart.origin.table.length = 37 := by decide +kernel

set_option maxHeartbeats 4000000 in
-- Reduce the five root counts and four corner counts for every candidate.
theorem infinity_count : Chart.infinity.table.length = 37 := by decide +kernel

set_option maxHeartbeats 4000000 in
-- Reduce the five root counts and four corner counts for every candidate.
theorem both_count : Chart.both.table.length = 6 := by decide +kernel

/-- Total number of initial candidates, including the two endpoint charts
with a single active endpoint and the chart with both endpoints active. -/
theorem initial_count : initial.length = 200 := by
  simp only [initial,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    positive_count,negative_count,origin_count,infinity_count,both_count]

end SPR.N9

