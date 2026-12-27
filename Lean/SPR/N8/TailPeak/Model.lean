import SPR.N8.TailPeak.Polys
import SPR.N8.TailPeak.Lower

/-!
# Real variables behind the scaled tests
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

namespace Test

open Mode

def f (k : Mode) (a : ℝ) := if k = slow then 1/2 else a/(2*a-1)
def g (k : Mode) (a : ℝ) := 2*(a-1+f k a)
def U (k : Mode) (a : ℝ) := Point.minimum a (f k a) (if k = slow then 0 else (f k a)^2)
def rate (k : Mode) (a z : ℝ) := if k = slow then z*(z-1) else (z-f k a)^2
def bound (k : Mode) (a : ℝ) := cut k (120*a)/240
def probe (a e : ℝ) := a+5*e/3

theorem den {a : ℝ} (k : Mode) (ha : 1 < a) : 0 < denom k (240 * a) := by
  simp only [denom,N,scale]
  split <;> norm_num
  linarith

theorem reU {a : ℝ} (k : Mode) (ha : 1 < a) :
    floorU k (240 * a) = (240 * denom k (240 * a)) ^ 2 * U k a := by
  have := show 0 < 2*a-1 by linarith
  by_cases h : k = slow <;> norm_num [h,floorU,U,f,N,scale,denom,Point.minimum] <;>
    field_simp <;> ring

theorem reG {a : ℝ} (k : Mode) (ha : 1 < a) :
    floorG k (240 * a) = 240 * denom k (240 * a) * g k a := by
  have := show 0 < 2*a-1 by linarith
  by_cases h : k = slow <;> norm_num [h,floorG,g,f,N,scale,denom] <;> field_simp; ring

theorem factor {a z : ℝ} (k : Mode) (ha : 1 < a) :
    (if k = slow then 720 * z * (720 * z - 3 * 240)
      else (720 * z * denom k (240 * a) - 3 * (240 * a) * 240) ^ 2) =
    (720 * denom k (240 * a)) ^ 2 * rate k a z := by
  have := show 0 < 2*a-1 by linarith
  by_cases h : k = slow <;> norm_num [h,denom,rate,f,N,scale] <;> field_simp <;> ring

end Test

end
end SPR.N8.TailPeak
