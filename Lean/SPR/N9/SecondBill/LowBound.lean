import SPR.N9.SecondBill.LowRay
import SPR.N9.SecondBill.LowRise
import SPR.N9.SecondBill.LowOuter
import SPR.N9.SecondBill.LowInner
import SPR.N9.SecondBill.LowFar
import SPR.N9.SecondBill.LowNear

/-!
# Both endpoints on the entire area ray
-/
namespace SPR.N9.SecondBill
noncomputable section

open Radial SPR.N8.Certificate
namespace Low

/-- The full three-distance and two-offset domain. -/
theorem bound (l : Bool) {h D i t R j F : ℝ} (P : Radius h D i t R j)
    (hf : max ((h+D+i)^3/(h+D)) ((t+R+j)^2) ≤ F) :
    0 ≤ form l h D i t R j F 1 := by
  apply conclude _ (rise l) P hf
  intro s
  cases l <;> cases s
  · exact outer
  · exact inner
  · exact far
  exact near

end Low

end
end SPR.N9.SecondBill
