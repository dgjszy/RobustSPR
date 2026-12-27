import SPR.N9.Hermite66.Reading
import SPR.N9.Hermite66.Cubic

/-!
# A single formula for general and short windows
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

theorem vpos : 0 < L.v := L.up.trans L.uv
theorem hpos : 0 < L.h := L.vpos.trans L.vh
theorem Hpos : 0 < L.H := sub_pos.mpr L.vh
theorem Upos : 0 < L.U := sub_pos.mpr (L.uv.trans L.vh)
theorem cpos : 0 < L.c := add_pos L.ap L.bp

theorem denom_pos {x : ℝ} (hx : 0 < x) : 0 < L.denom x := by
  unfold denom
  have := L.Hpos
  have := L.Upos
  have := L.hpos
  positivity

/-- Measured in the same units at both ends of the window. -/
structure Fits (W R : ℝ[X]) (l : ℝ) : Prop where
  degree : R.natDegree ≤ 3
  left : (L.gap W R l).eval L.m = 0
  left' : (L.gap W R l).derivative.eval L.m = 0
  right : (L.gap W R l).eval L.p = 0
  right' : (L.gap W R l).derivative.eval L.p = 0

variable {W R : ℝ[X]} {l : ℝ}

theorem identity (h : L.Fits W R l) :
    let A := L.denom L.a * (L.H+L.a)^2
    let B := L.denom L.c * (L.H+L.c)^2
    let z := L.val W L.c*A-L.val W L.a*B
    let f := L.slope W L.a*B
    let g := L.slope W L.c*A
    L.b^3*L.denom L.a*L.denom L.c*R.eval L.v =
      L.b*(z-L.b*f)-(l-L.p)*(L.b*(f+g)-2*z) := by
  obtain ⟨hm,hm'⟩ := L.read (x := L.a) h.left h.left'
  obtain ⟨hp,hp'⟩ := L.read (x := L.c) h.right h.right'
  rw [show l-(L.h+L.a) = l-L.p+L.b by unfold p c; ring] at hm hm'
  exact eliminate (add_pos L.Hpos L.ap) (add_pos L.Hpos L.cpos)
    (L.cubic h.degree) hm hp hm' hp'

end Window

end
end SPR.N9.Hermite66
