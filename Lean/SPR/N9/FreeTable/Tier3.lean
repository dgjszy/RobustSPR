import SPR.N9.FreeTable.Tier1

/-!
# Exact coefficient comparisons for 2 ≤ τ < 4

Each theorem covers both finite coefficient ranges, then the twenty
corresponding three-variable comparisons. The two import chains bound
the number of large integer evaluations during a library build.
-/

namespace SPR.N9.FreeTable.Tier3

set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 40000000

theorem smallChecked : Checked t3 small := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem largeChecked : Checked t3 large := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem shortChecked : Checked t3 short := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem firstChecked : Checked t3 first := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem lastChecked : Checked t3 last := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

theorem tailChecked : Checked t3 (span 4 0) := by
  constructor
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> decide +kernel

end SPR.N9.FreeTable.Tier3
