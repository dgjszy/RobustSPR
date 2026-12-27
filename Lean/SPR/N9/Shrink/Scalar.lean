import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scalar bound for the early pair after scaling

Only the side of the point z = B matters. On the left a completed
square suffices. On the right the gap is a sum of positive terms.
-/

namespace SPR.N9.Shrink

variable {B z : ℝ}

private theorem left (hb : 0 < B) (h₁ : B < 1) (hz : 0 ≤ z) (hz' : z ≤ B)
    (hd : 0 ≤ 4 * B - 2 * z - z ^ 2) :
    (4+3*z+3*B)*z*(1+z-B)*(4*B-2*z-z^2) ≤ 2*B*(1+B)*(1+4*B) := by
  have hn : 0 ≤ 1 + z - B := by linarith
  have hs : z * (4*B - 2*z - z^2) ≤ 2*B^2 := by
    linarith only [sq_nonneg (B-z),show 0 ≤ z^3 by positivity]
  have hf : B*(4+6*B) ≤ (1+B)*(1+4*B) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h₁.le) (show 0 ≤ 1+2*B by positivity)]
  calc
    _ = (4+3*z+3*B)*(1+z-B)*(z*(4*B-2*z-z^2)) := by ring
    _ ≤ (4+6*B)*1*(2*B^2) := by
      gcongr ?_ * ?_ * ?_ <;> linarith
    _ = 2*B*(B*(4+6*B)) := by ring
    _ ≤ 2*B*((1+B)*(1+4*B)) := by gcongr
    _ = _ := by ring

private theorem right (hb : 0 < B) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (4+3*(B+x)+3*B)*(B+x)*(1+(B+x)-B)*(4*B-2*(B+x)-(B+x)^2) ≤
      2*B*(1+B)*(1+4*B) := by
  apply sub_nonneg.mp
  rw [show 2*B*(1+B)*(1+4*B) -
      (4+3*(B+x)+3*B)*(B+x)*(1+(B+x)-B)*(4*B-2*(B+x)-(B+x)^2) =
    6*B^4 + 2*B^2*(1-x) + 2*B + 3*x^5 + x^4*(15*B+13) + x^3*(27*B^2+39*B+18) +
    x^2*(21*B^3+33*B^2+24*B+8) + x*(6*B^4+13*B^3) by ring]
  have := sub_nonneg.mpr hx'
  positivity

/-- The only two-variable estimate in the scaled contradiction. -/
theorem scalar (hb : 0 < B) (h₁ : B < 1) {h : ℝ} (hh : 1 ≤ h) (hs : h ^ 2 ≤ 1 + 4 * B) :
    (1+3*(h+B))*(h-B)*(h-1)*(1+4*B-h^2) ≤ 2*B*(1+B)*(1+4*B) := by
  let z := h-1
  have hz : 0 ≤ z := sub_nonneg.mpr hh
  have he : h = 1 + z := by unfold z; ring
  rw [he] at hs ⊢
  rw [show (1+3*(1+z+B))*(1+z-B)*(1+z-1)*(1+4*B-(1+z)^2) =
    (4+3*z+3*B)*z*(1+z-B)*(4*B-2*z-z^2) by ring]
  rcases le_total z B with hl|hr
  · exact left hb h₁ hz hl (by linarith)
  have hx : z - B ≤ 1 := by linarith only [sq_nonneg z,hs,h₁]
  convert right hb (sub_nonneg.mpr hr) hx using 1
  ring

end SPR.N9.Shrink

