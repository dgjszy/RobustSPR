import SPR.N9.Hermite66.Form

/-!
# Two comparisons for each term of the width cone
-/
namespace SPR.N9.Hermite66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem passed0 : Passed 0 := by
  intro j k s t
  fin_cases j <;> fin_cases k <;> cases s <;> cases t <;> decide +kernel

theorem passed1 : Passed 1 := by
  intro j k s t
  fin_cases j <;> fin_cases k <;> cases s <;> cases t <;> decide +kernel

theorem passed2 : Passed 2 := by
  intro j k s t
  fin_cases j <;> fin_cases k <;> cases s <;> cases t <;> decide +kernel

theorem passed3 : Passed 3 := by
  intro j k s t
  fin_cases j <;> fin_cases k <;> cases s <;> cases t <;> decide +kernel

theorem passed4 : Passed 4 := by
  intro j k s t
  fin_cases j <;> fin_cases k <;> cases s <;> cases t <;> decide +kernel

theorem passed (i : Fin 5) : Passed i := by
  fin_cases i
  · exact passed0
  · exact passed1
  · exact passed2
  · exact passed3
  · exact passed4

end
end SPR.N9.Hermite66
