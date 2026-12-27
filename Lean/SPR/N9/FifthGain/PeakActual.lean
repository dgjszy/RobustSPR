import SPR.N9.FifthGain.PeakLine

/-!
# The actual maximizing row retains the full high intercept

We do not replace the maximizing row by the next row or assume
that the maximizing index is unique.
-/

noncomputable section
namespace SPR.N9.Chord9
open Pencil Split Secant

variable (M : Face)

theorem first_below : first M < (low M).s :=
  rate_small (pp M _) (low M).rc (Low.prod (pp M _) (small M _).le (low M).ci)
    (Low.prod (pp M _) (small M _).le (low M).si)

theorem second_below : second M < (low M).P :=
  rate_small (pp M _) (low M).RH (Low.prod (pp M _) (small M _).le (low M).hi)
    (Low.prod (pp M _) (small M _).le (low M).pi)

variable {M} (p : Peak M)

theorem low_cut :
    1 - first M * second M * p.x * y M <
      cut p.x (y M) ((low M).full p.x) ((low M).full (y M)) := by
  have hx := p.gap.le.trans (small M _).le
  have hy : 0 < y M := pp M _
  have hs : y M ≤ 1 := (small M _).le
  apply product_intercept p.xp p.gap (left_good M) (right_good M)
  · exact concave p.xp p.gap (Low.prod p.xp hx (low M).ci) (Low.prod hy hs (low M).ci)
      (low M).rc (low M).cs
  exact concave p.xp p.gap (Low.prod p.xp hx (low M).hi) (Low.prod hy hs (low M).hi)
    (low M).RH (low M).HP

/-- The strict comparison keeps the intercept of the high pair intact. -/
theorem retain_cut :
    1 - first M * second M * p.x * y M <
      Middle.inverseMax M * cut p.x (y M) (highPair M p.x) (highPair M (y M)) := by
  apply (low_cut p).trans
  have he : (low M).full p.x = Middle.inverseMax M * highPair M p.x := by
    rw [p.hit]
    exact reading M _
  have hd : Middle.inverseMax M * highPair M (y M) < (low M).full (y M) := by
    rw [y,reading]
    exact mul_lt_mul_of_pos_right (Descent.drop M) (high_pos M _)
  unfold Secant.cut
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right (by rw [he]; linarith only [mul_lt_mul_of_pos_left hd p.xp])
    (sub_pos.mpr p.gap)

def lost := (w M 5 / i M - w M 4 / i M) * (w M 5 / i M - (H M).i / i M)

theorem high_cut :
    1 - first M * second M * p.x * y M <
      Middle.inverseMax M * (1 - p.x * y M * lost (M := M) /
        ((1 - w M 5 / i M * p.x) * (1 - w M 5 / i M * y M))) := by
  have h := pair_cut (a := w M 4 / i M) (b := (H M).i / i M)
    p.gap (domain M _) (domain M _)
  rw [mul_assoc (p.x * y M)] at h
  unfold lost
  rw [← h,sub_sub_cancel]
  exact retain_cut p

end SPR.N9.Chord9
end
