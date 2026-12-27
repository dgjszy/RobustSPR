import SPR.N9.FreeTable.Tier2

/-!
# Exact coefficient comparisons for 4 ≤ τ < 8

Each theorem covers both finite coefficient ranges, then the twenty
corresponding three-variable comparisons. The two import chains bound
the number of large integer evaluations during a library build.
-/

namespace SPR.N9.FreeTable.Tier4

set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 40000000

theorem smallChecked : Checked t4 small := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem largeChecked : Checked t4 large := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem shortChecked : Checked t4 short := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem firstChecked : Checked t4 first := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem lastChecked : Checked t4 last := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem tailChecked : Checked t4 (span 4 0) := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

end SPR.N9.FreeTable.Tier4
