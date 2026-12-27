import SPR.N9.FourValues.Monic
import SPR.N9.FourValues.Other
import SPR.N9.FourValues.Three

/-!
# Three same-axis readings in the original and reciprocal charts

Directly read the odd width at τ,v,x. In reverse order the original odd
width is reflected and belongs to the other axis, with a zero constant.
At w,v,q divide by t before using the cubic tests. The two sets of readings
are independently reconstructed at their true scales.
-/
namespace SPR.N9.SixValues.Rows
noncomputable section
open Polynomial Shift FourValues

variable {D : Data} (R : Rows D)

def slice (rev : Bool) : Prop :=
  if rev then Jet.Three R.jw.peel R.jv.peel R.jq.peel
  else Jet.Three R.firstF R.fifthF R.sixthF

theorem direct_slice (h : MonicChart D false) : R.slice false := by
  change Jet.Three R.firstF R.fifthF R.sixthF
  rw [R.read_first,R.read_fifth,R.read_sixth]
  have hd : (D.W true).natDegree ≤ 4 :=
    (natDegree_sub_le _ _).trans (max_le (R.ok.deg _ _) (R.ok.deg _ _))
  have h3 : (D.W true).natDegree ≤ 3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rcases eq_or_lt_of_le (show 4 ≤ k by omega) with e | e
    · subst k
      exact h.missing
    · exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt e)
  apply Jet.three h3 _ R.τv R.vx
  intro k hk
  exact h.lengths true k (by omega) (Or.inr (show k ≠ 4 by omega))

theorem reciprocal_slice (h : MonicChart D true) : R.slice true := by
  have hz : (D.W false).coeff 0 = 0 := h.missing
  change Jet.Three R.jw.peel R.jv.peel R.jq.peel
  rw [R.read_w,R.read_v,R.read_q,Jet.peel_div hz (show 0 < R.w.t from R.fourth.pos),
    Jet.peel_div hz (show 0 < R.v.t from R.fifth.pos),
    Jet.peel_div hz (show 0 < R.q.t from R.last.pos)]
  have hd : (D.W false).divX.natDegree ≤ 3 := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    have ht := width_deg R.ok
    omega
  apply Jet.three hd _ R.wv R.vq
  intro k hk
  rw [coeff_divX]
  exact h.lengths false (k+1) (by omega) (Or.inr (Nat.succ_ne_zero k))

/-- The missing one of the ten coefficients is determined by the chart. -/
theorem slice_test {rev : Bool} (h : MonicChart D rev) : R.slice rev := by
  cases rev
  · exact R.direct_slice h
  · exact R.reciprocal_slice h

end
end SPR.N9.SixValues.Rows
