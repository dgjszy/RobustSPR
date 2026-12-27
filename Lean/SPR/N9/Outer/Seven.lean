import SPR.N9.Outer.Match
import SPR.N9.Ratio.Four

/-!
# The 77 exclusion at a saturated lower corner

The relation on the two original 77 contacts and the third power
bound on the odd width are used together with the comparison on H minus.
-/

namespace SPR.N9.Outer

open Polynomial SPR.General SPR.General.Loss Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}

theorem no_seven (a : Mark R 0 true) (m : Mark R 4 false) (n : Mark R 4 true)
    (x : Mark R 7 false) (y : Mark R 7 true) (l : Mark R 8 false) : False := by
  have h := x.pair y
  have hh := (four_cuts R.ref false false a.pos (a.lt m (by decide))
    (m.pair n) (n.lt l (by decide))
    (a.zero _ _ (by decide) (by decide)) (m.zero _ _ (by decide) (by decide))
    (n.zero _ _ (by decide) (by decide)) (l.zero _ _ (by decide) (by decide))
    x.pos h (x.neighbor_pos true false true (by decide) (by decide))
    (y.neighbor_pos true false true (by decide) (by decide))).2
  have eq := x.neighbor_growth y true false true (by decide) (by decide)
  change growth x.x y.x (face K b false false false) = _ at eq
  have he := x.balance y false true (by decide) (by decide)
  have hd : growth x.x y.x (width K true) ≤ 3 * step x.x y.x 0 :=
    (width_growth R.ref true x.pos h).2
  linarith only [hh,eq,he,hd,lower_growth x y l,match_lower a m n x y l]

end SPR.N9.Outer

