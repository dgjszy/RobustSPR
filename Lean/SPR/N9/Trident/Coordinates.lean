import SPR.N9.Trident.Excess
import SPR.N9.Trident.Link
import SPR.N8.QuarticCost.Expand

/-!
# Returning the two product bounds to physical units
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Triple (Window)
open QuarticCost

namespace Physical

variable {B : Data} {I : Interp B} {P : Project I} {R : Coordinates P} {W : Window}
  (U : Link R W)

include U

theorem ho : (1 + W.O) * B.v = I.Ω := by linarith only [U.o]
theorem hp : (1 + W.P) * B.v = R.k := by linarith only [U.p]
theorem hx : W.x * B.v = R.k - I.Ω := by
  unfold Window.x
  linarith only [U.p,U.o]
theorem hv : W.v * B.v = R.n - I.Ω := by
  unfold Window.v
  linarith only [U.n,U.o]

theorem product :
    (R.k - I.Ω) * (R.n - I.Ω) = W.b * (I.Ω - B.v) * B.v := by
  rw [← hx U,← hv U,← U.o]
  linear_combination -B.v ^ 2 * Quote.bo W

theorem cap (hm : B.L.m < 0) : W.b ≤ (1 + W.z) * (1 + W.O) := by
  have h := excess R hm
  rw [product U,← U.z] at h
  apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr I.vo) B.vpos)
  linear_combination h - (1 + W.z) * (I.Ω - B.v) * (ho U)

theorem cap' (hm : B.L.m < 0) (hf : W.f = 1) : W.b ≤ 1 + W.O := by
  have h := largeExcess R hm (U.high hf)
  rw [product U] at h
  apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr I.vo) B.vpos)
  linear_combination h - (I.Ω - B.v) * (ho U)

end Physical

end
end SPR.N9.Trident

