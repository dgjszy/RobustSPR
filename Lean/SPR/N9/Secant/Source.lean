import SPR.N9.Secant.Tangent
import SPR.N9.Pencil.Node

/-!
# The low pair and the high pair in true original units
-/

namespace SPR.N9.Secant

noncomputable section

open Pencil Split Bands

variable (M : Face)

abbrev i := (E M).i
abbrev w := M.D.w

theorem wi : w M 3 < i M :=
  lt_trans (M.left 3 3 (by decide) (by decide)) (middle M).2.2

theorem piw : (E M).π < w M 3 :=
  lt_trans (middle M).1 (M.right 2 3 (by decide) (by decide))

theorem cc : w M 2 < (E M).π := (M.cBetween true 0).2 1 (by decide)

theorem ip : 0 < i M := (E M).ip

theorem ih : i M < (H M).i := M.bands false false true false 1 1 (by decide)

theorem hw : (H M).i < w M 5 := (M.xBetween false 2).2 1 (by decide)

/-- Only three weak roots and the first three true bands enter this array. -/
def low : Low where
  r := w M 1 / i M
  c := w M 2 / i M
  s := w M 3 / i M
  R := (E M).ρ / i M
  H := (H M).α / i M
  P := (E M).π / i M
  rp := div_pos (M.wp 1 (by decide) (by decide)) (ip M)
  rc := div_lt_div_of_pos_right (M.wm 1 2 (by decide) (by decide) (by decide)) (ip M)
  cs := div_lt_div_of_pos_right (M.wm 2 3 (by decide) (by decide) (by decide)) (ip M)
  si := (div_lt_one (ip M)).mpr (wi M)
  RH := div_lt_div_of_pos_right (M.bands false true true false 0 0 (by decide)) (ip M)
  HP := div_lt_div_of_pos_right (M.bands true false false true 0 1 (by decide)) (ip M)
  cp := div_lt_div_of_pos_right (cc M) (ip M)
  ps := div_lt_div_of_pos_right (piw M) (ip M)

def highPair := pair (w M 4 / i M) ((H M).i / i M) (w M 5 / i M)

abbrev pos (N : Node M) := i M / N.T

theorem small (N : Node M) : pos M N < 1 :=
  (div_lt_one N.tp).mpr ((ih M).trans N.hi)

theorem pp (N : Node M) : 0 < pos M N := div_pos (ip M) N.tp

theorem scaled (N : Node M) (u : ℝ) :
    u / i M * pos M N = u / N.T := by
  rw [pos]
  field_simp [(ip M).ne']

theorem domain (N : Node M) : w M 5 / i M * pos M N < 1 := by
  rw [scaled]
  exact (div_lt_one N.tp).mpr N.weak

theorem den (N : Node M) :
    highPair M (pos M N) = N.B (w M 4) * N.B (H M).i / N.B (w M 5) := by
  rw [highPair,pair,scaled,scaled,scaled]
  rfl

theorem high_pos (N : Node M) : 0 < highPair M (pos M N) := by
  rw [den]
  exact div_pos (mul_pos (N.Bw 4 (by decide) (by decide)) (N.Bpos N.hi))
    (N.Bw 5 (by decide) (by decide))

theorem numerator (N : Node M) :
    (low M).full (pos M N) =
      (N.B (w M 1) * N.B (w M 3) / N.B (w M 2)) *
      (N.B (E M).ρ * N.B (E M).π / N.B (H M).α) := by
  simp only [Low.full,Low.A,Low.B,low,pair,scaled]
  rfl

end
end SPR.N9.Secant

