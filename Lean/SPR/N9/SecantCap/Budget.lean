import SPR.N9.SecantCap.Crest
import SPR.N9.EarlyCharge.Window

/-!
# The positive part with a square-root deduction

Both factors refer to the same fifth position. Estimate the product
before moving that position to the fourth weak root.
-/

noncomputable section
namespace SPR.N9.SecantCap
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)
open PeakReserve

variable (M : Face)

def remainder :=
  cost ((l M - s M) ^ 2) (highResidue M) / (l M - s M) ^ 2

def reserve := (l M - s M) * remainder M / ResiduePair.S M

theorem distance : 0 < l M - s M := sub_pos.mpr ((sz M).trans (zl M))

theorem adjusted :
    (f M - s M) * max 0 (ResiduePair.C M) ≤ (l M - s M) * remainder M := by
  have hp := distance M
  have ht := crest (sub_pos.mpr ((sv M).trans (vf M))) (sub_lt_sub_right (fl M) (s M))
    (sub_pos.mpr ((vf M).trans (fl M))) (sub_le_sub_left (sv M).le (l M)) (high_pos M).le
  rw [sub_sub_sub_cancel_right] at ht
  apply le_trans ht
  rw [remainder]
  exact le_of_eq (by field_simp)

theorem bound :
    ResiduePair.S M * ResiduePair.residual M <
      (s M - r M) * ((z M - s M) * (l M - s M) * remainder M) := by
  apply lt_of_lt_of_le (ResiduePair.keep M)
  apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr (ResiduePair.LT M)).le
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul (sub_le_sub_right (vi M).le _) (adjusted M)
    (mul_nonneg (sub_pos.mpr ((sv M).trans (vf M))).le (le_max_left _ _))
    (sub_pos.mpr (sz M)).le

theorem reserve_nonneg : 0 ≤ reserve M :=
  div_nonneg (mul_nonneg (distance M).le
    (div_nonneg (nonneg _ _) (sq_nonneg _))) (ResiduePair.charged M).le

/-- The fourth and fifth rows, with no remaining abscissa. -/
theorem paired :
    (s M - e M) / (z M - s M) < reserve M +
      ((c M - r M) * reserve M + (c M - r M) / (l M - r M) * (l M - e M)) /
        (z M - c M) :=
  EarlyCharge.reading (rc M) (RiseData.cs M) (sz M) (zl M)
    (ResiduePair.charged M) (H := remainder M) (bound M)

end SPR.N9.SecantCap
end
