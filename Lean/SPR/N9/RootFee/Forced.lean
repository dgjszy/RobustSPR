import SPR.N9.RootFee.Pair
import SPR.N9.RootFee.Third
import SPR.N9.RootFee.Fourth
import SPR.N9.Triangle.Scale

/-!
# A strict high-root gap at the actual first upper odd root

The same six physical parameters pay for the two early readings,
the third comparison and the fourth charge after the fifth secant.
No relative ordering of the early weak root c and e is imposed.
-/

noncomputable section
namespace SPR.N9.RootFee
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

/-- For the remaining regular word the high quotient must exceed
17/12 times the actual inverse extremal price, even at e. -/
theorem forced :
    inverseMax M * (17 / 12) * (l M - e M) < h M - e M := by
  by_contra! hh
  exact Triangle.physical (R_pos M) (Rη M) (ηe M) (eP M)
    (by rw [add_comm]; exact total M) (distance M).le (even M).le (fee M)
    (rp M) ((rb M).trans (bR M)) (R_c M) (cP M) (Ps M) (sz M)
    (first M hh) (second M hh) (third M hh) (fourth M hh)

/-- The comparison is also strict at all later positions below L. -/
theorem later {t : ℝ} (he : e M ≤ t) (hl : t < l M) :
    inverseMax M * (17 / 12) * (l M - t) < h M - t := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (le' M)).le
  linarith only [mul_lt_mul_of_pos_right (forced M) (sub_pos.mpr hl),
    mul_nonneg (sub_nonneg.mpr he) (sub_pos.mpr (lh M)).le]

end SPR.N9.RootFee
end
