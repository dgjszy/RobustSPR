import SPR.N9.Twin.Nest

/-!
# Signs of the root comparison on the three complementary ranges
-/
namespace SPR.N9.Twin
noncomputable section

open Set
variable {P Q : Segment}
namespace Nest
variable (N : Nest P Q)
include N

theorem compare {a b : ℝ} (h : a ≤ b) (g : b ≤ 0 ∨ 1 ≤ a) :
    P.val b - P.val a ≤ Q.val b - Q.val a := by
  have outside (r : ℝ) (hr : r ∈ Icc a b) : r < P.x ∨ P.y < r :=
    g.imp (fun e => (hr.2.trans e).trans_lt P.xp) (fun e => P.y1.trans_le (e.trans hr.1))
  have ht : MonotoneOn (fun u => Q.val u - P.val u) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => 1 / Q.denom r - 1 / P.denom r)
      (convex_Icc a b) (fun r hr => (N.move (outside r hr)).continuousAt.continuousWithinAt)
      (fun r hr => (N.move (outside r (interior_subset hr))).hasDerivWithinAt) ?_
    intro r hr
    have hh : r ∈ Icc a b := interior_subset hr
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (N.denom_pos (outside r hh)).2
    rw [← sub_nonneg,N.diff]
    refine mul_nonneg ?_ (sub_nonneg.mpr N.sums)
    rcases g with hl|hl
    · exact mul_nonneg_of_nonpos_of_nonpos (hh.2.trans hl)
        (sub_nonpos.mpr (hh.2.trans (hl.trans zero_le_one)))
    exact mul_nonneg (zero_le_one.trans (hl.trans hh.1)) (sub_nonneg.mpr (hl.trans hh.1))
  linarith only [ht (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h]

theorem inside {a b : ℝ} (h : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (g : b < P.x ∨ P.y < a) :
    P.val a - P.val b ≤ Q.val a - Q.val b := by
  have outside (r : ℝ) (hr : r ∈ Icc a b) : r < P.x ∨ P.y < r :=
    g.imp (fun e => hr.2.trans_lt e) (fun e => e.trans_le hr.1)
  have ht : AntitoneOn (fun u => Q.val u - P.val u) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => 1 / Q.denom r - 1 / P.denom r)
      (convex_Icc a b) (fun r hr => (N.move (outside r hr)).continuousAt.continuousWithinAt)
      (fun r hr => (N.move (outside r (interior_subset hr))).hasDerivWithinAt) ?_
    intro r hr
    have hh : r ∈ Icc a b := interior_subset hr
    apply sub_nonpos.mpr
    apply one_div_le_one_div_of_le (N.denom_pos (outside r hh)).1
    rw [← sub_nonpos,N.diff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (ha.trans hh.1) (sub_nonpos.mpr (hh.2.trans hb)))
      (sub_nonneg.mpr N.sums)
  linarith only [ht (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h]

end Nest

end
end SPR.N9.Twin
