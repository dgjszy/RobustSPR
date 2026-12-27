import Mathlib.Tactic

/-!
# Positive secant drops bounded by one
-/
namespace SPR.N9.RatioCost
noncomputable section

namespace Finite
variable {x y z r s t a : ℝ}

def drop (x y r s : ℝ) := (r - s) / (y - x)
def pole (a x r : ℝ) := (1 - a * x) * r / (1 + a * r)
def grow (a x r : ℝ) := r / (1 + a * (x + r))
def scale (a x r : ℝ) := (1 - a * x) / (1 + a * r)

/-- Positive decreasing readings with nondecreasing x + r. -/
structure Pair (x y r s : ℝ) : Prop where
  xp : 0 < x
  xy : x < y
  y1 : y < 1
  sp : 0 < s
  sr : s < r
  lip : x + r ≤ y + s

namespace Pair
variable (P : Pair x y r s)
include P
theorem yp : 0 < y := P.xp.trans P.xy
theorem rp : 0 < r := P.sp.trans P.sr
theorem x1 : x < 1 := P.xy.trans P.y1
theorem diff : 0 < y - x := sub_pos.mpr P.xy
theorem pos : 0 < drop x y r s := div_pos (sub_pos.mpr P.sr) P.diff
theorem bound : drop x y r s ≤ 1 :=
  (div_le_one P.diff).mpr (by linarith only [P.lip])
end Pair

theorem den (ha : 0 ≤ a) (hr : 0 < r) : 0 < 1 + a * r :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha hr.le)
theorem num (ha : a ≤ 1) (hx : 0 < x) (hx' : x < 1) : 0 < 1 - a * x :=
  sub_pos.mpr ((mul_le_of_le_one_left hx.le ha).trans_lt hx')
theorem smaller (ha : 0 ≤ a) (hx : 0 < x) (hr : 0 < r) : scale a x r ≤ 1 := by
  rw [scale,div_le_one (den ha hr)]
  exact (sub_le_self _ (mul_nonneg ha hx.le)).trans
    (le_add_of_nonneg_right (mul_nonneg ha hr.le))
theorem larger (hu : a ≤ 1) (ha : 0 ≤ a) (hx : 0 < x) (hx' : x < 1)
    (hr : 0 < r) : 0 < scale a x r := div_pos (num hu hx hx') (den ha hr)

theorem Pair.order (P : Pair x y r s) (ha : 0 ≤ a) :
    scale a y s ≤ scale a x r := by
  rw [scale,scale,div_le_div_iff₀ (den ha P.sp) (den ha P.rp)]
  have h := mul_le_mul_of_nonneg_left P.lip ha
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul P.xy.le P.sr.le P.sp.le P.yp.le) (sq_nonneg a)
  linarith only [h,hh]

/-- Three actual abscissas, no differentiability or extension assumption. -/
structure Chain (x y z r s t : ℝ) : Prop where
  left : Pair x y r s
  right : Pair y z s t
  bend : drop y z s t ≤ drop x y r s

end Finite

end
end SPR.N9.RatioCost
