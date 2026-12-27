import SPR.N9.SecondBill.HighRay
import SPR.N9.SecondBill.HighRise
import SPR.N9.SecondBill.HighOuter
import SPR.N9.SecondBill.HighInner
import SPR.N9.SecondBill.HighFar
import SPR.N9.SecondBill.HighNear

/-!
# Both endpoints on the entire area ray
-/
namespace SPR.N9.SecondBill
noncomputable section

open Radial SPR.N8.Certificate
namespace High

/-- The full three-distance and two-offset domain. -/
theorem bound (l : Bool) {h D i t R j F : ℝ} (P : Radius h D i t R j)
    (hf : max ((h+D+i)^3/(h+D)) ((t+R+j)^2) ≤ F) :
    0 ≤ form l h D i t R j F 1 := by
  apply conclude _ (rise l) P hf
  intro s
  cases l <;> cases s
  · exact Pack.valid outer
  · exact Pack.valid inner
  · exact Pack.retain far
  exact Pack.valid near

end High

end
end SPR.N9.SecondBill
