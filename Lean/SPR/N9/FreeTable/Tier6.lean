import SPR.N9.FreeTable.Tier4

/-!
# Exact coefficient comparisons for 16 ≤ τ

Each theorem covers both finite coefficient ranges, then the twenty
corresponding three-variable comparisons. The two import chains bound
the number of large integer evaluations during a library build.
-/

namespace SPR.N9.FreeTable.Tier6

set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 40000000

theorem smallChecked : Checked t6 small := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem largeChecked : Checked t6 large := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem shortChecked : Checked t6 short := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem firstChecked : Checked t6 first := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem lastChecked : Checked t6 last := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem fourChecked : Checked t6 (span 4 6) := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem sixChecked : Checked t6 (span 6 8) := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem tailChecked : Checked t6 (span 8 0) := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

end SPR.N9.FreeTable.Tier6
