import SPR.N9.Slant.Application
import SPR.N9.Slant.Comparison

/-!
# The actual early contact and the final strict comparison
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Axis

variable {B : Data} (F : Axis B)

theorem first (hj : 2 * B.y ≤ B.j) (hq : B.L.m ^ 2 ≤ B.L.p) :
    big F.h F.n F.x * (1 - F.i * F.h + support F.t F.w F.i * F.h ^ 2) ≤
      (1 + F.k * F.h) * (1 + F.K * F.h) * (1 - F.h) := by
  have hh := F.leftDiff
  rw [diff,F.earlyV,F.earlyD,T₀] at hh
  have hp : 0 < big F.h F.n F.x := mul_pos (add_pos zero_lt_one (mul_pos F.hp F.np))
    (add_pos zero_lt_one (mul_pos F.hp F.xp))
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos F.th (sub_pos.mpr F.Ch)) hp)
  linarith only [hh,mul_le_mul_of_nonneg_left (F.firstBound hj hq) (sq_nonneg (big F.h F.n F.x))]

theorem last (hq : B.L.m ^ 2 ≤ B.L.p) :
    (F.n - F.w) * (F.x - F.w) * price F.t F.w F.i <
      F.w * (F.k - F.w) * (F.K - F.w) * (1 + F.w) := by
  have hh := F.rightDiff
  have hp := F.wp
  unfold V R₀ T at hh
  field_simp at hh
  have hx := F.wk.trans F.kx
  have ha := mul_pos (sub_pos.mpr (hx.trans F.xn)) (sub_pos.mpr hx)
  apply lt_of_mul_lt_mul_left _ (mul_pos (add_pos hp F.tp)
    (add_pos hp ((F.tp.trans F.tA).trans F.AC))).le
  linarith only [hh,mul_le_mul_of_nonneg_left (F.lastBound hq) ha.le]

end Axis

end
end SPR.N9.Slant

