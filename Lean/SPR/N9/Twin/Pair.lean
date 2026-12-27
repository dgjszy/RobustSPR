import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# A kernel for shortening several logarithmic comparisons at once
-/
namespace SPR.N9.Twin
noncomputable section

def odds (x : ℝ) := x / (1 - x)

/-- Abscissas of a strictly ordered subinterval of (0,1). -/
structure Segment where
  x : ℝ
  y : ℝ
  xp : 0 < x
  xy : x < y
  y1 : y < 1

namespace Segment
variable (P : Segment)
def length := odds P.y - odds P.x
def val (r : ℝ) := (Real.log (P.y - r) - Real.log (P.x - r)) / P.length
def denom (r : ℝ) := ((1 - r) * odds P.x - r) * ((1 - r) * odds P.y - r)

theorem x1 : P.x < 1 := P.xy.trans P.y1
theorem yp : 0 < P.y := P.xp.trans P.xy
theorem len : P.length = (P.y - P.x) / ((1 - P.x) * (1 - P.y)) := by
  have hx := sub_pos.mpr P.x1
  have hy := sub_pos.mpr P.y1
  unfold length odds
  field_simp
  ring
theorem pos : 0 < P.length := by
  rw [P.len]
  exact div_pos (sub_pos.mpr P.xy) (mul_pos (sub_pos.mpr P.x1) (sub_pos.mpr P.y1))

theorem factors (r : ℝ) :
    P.denom r = (P.x - r) * (P.y - r) / ((1 - P.x) * (1 - P.y)) := by
  have hx := sub_pos.mpr P.x1
  have hy := sub_pos.mpr P.y1
  unfold denom odds
  field_simp
  ring

theorem deriv {r : ℝ} (hx : P.x ≠ r) (hy : P.y ≠ r) :
    HasDerivAt P.val (1 / P.denom r) r := by
  have h₁ := sub_ne_zero.mpr hx
  have h₂ := sub_ne_zero.mpr hy
  have hu := sub_pos.mpr P.x1
  have hv := sub_pos.mpr P.y1
  have hd := sub_pos.mpr P.xy
  have h := ((((hasDerivAt_const r P.y).sub (hasDerivAt_id' r)).log h₂).sub
    (((hasDerivAt_const r P.x).sub (hasDerivAt_id' r)).log h₁)).div_const P.length
  convert! h using 1
  simp only [Pi.sub_apply]
  rw [P.factors,P.len]
  field_simp
  ring
end Segment

end
end SPR.N9.Twin
