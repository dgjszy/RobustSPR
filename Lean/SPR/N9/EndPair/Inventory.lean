import SPR.N9.EndPair.Close

/-!
# Independent inventory for the physical and limit lists
Each entry includes its chart. We compare all live digits, preserving leading zeroes.
No external evaluation, sorting or computed count is used to prove these equalities.
-/
namespace SPR.N9.EndPair.Inventory

/-- Retain the chart as well as all unpadded digits. -/
def entry (d : Pattern) : SPR.N9.Chart × List ℕ := (d.chart,d.word)

/-- First entry shared by both lists. -/
def first : SPR.N9.Chart × List ℕ := (.positive,[0,2,2,4,4,5,5,6,7,8])

/-- Common suffix in the canonical order of the three cuts. -/
def tail : List (SPR.N9.Chart × List ℕ) :=
  [(.positive,[0,1,2,3,3,5,5,6,7,8]),
   (.positive,[0,2,2,3,4,5,5,6,6,8]),
   (.positive,[0,2,2,3,3,4,5,6,6,8]),
   (.positive,[0,1,2,3,3,4,4,6,6,8]),
   (.positive,[0,2,2,3,4,5,5,6,6,7]),
   (.positive,[0,1,1,3,3,4,5,6,6,7]),
   (.origin,[1,3,3,4,4,5,6,7,7]),
   (.origin,[1,2,2,4,4,5,6,7,7]),
   (.origin,[1,2,2,3,4,5,5,6,7]),
   (.infinity,[1,2,3,3,4,5,6,6,7]),
   (.infinity,[1,1,2,3,4,4,6,6,7]),
   (.infinity,[1,1,2,3,4,4,5,5,7])]

set_option maxHeartbeats 48000000 in
-- Evaluate all chart tests and compare live digits in kernel enumeration order.
/-- Fourteen candidates before applying the additional limit-model test. -/
theorem physical : Gateway.exclusion.remaining.map entry =
    first :: (.positive,[0,2,2,3,4,5,5,6,7,8]) :: tail := by decide +kernel

set_option maxHeartbeats 48000000 in
-- Repeat from the definition with the additional witness test.
/-- The thirteen words in the exact limit-witness criterion. -/
theorem witnesses : EndPair.remaining.map entry = first :: tail := by decide +kernel

end SPR.N9.EndPair.Inventory
