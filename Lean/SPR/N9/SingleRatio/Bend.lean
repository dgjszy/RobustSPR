import SPR.N9.SingleRatio.Cross

/-!
# Lower bounds on the corrected odd pole

The function a + d / (a + d) is increasing up to the actual pole u in
the comparison below because u is above 1. The comparison allows
the lower bound for d to be zero.
-/

noncomputable section
namespace SPR.N9.SingleRatio
open SingleScale Dyadic SingleCalc WindowProof
variable {t : Layout} {T d : ℕ}

theorem bend_pos (ht : t.T ≤ val T) (hh : val T ≤ 1) (d : ℕ) :
    0 < val (bend T d) := by
  have hp := positive.mp (t.Tp.trans_le ht)
  have hv := Dyadic.le.mp (hh.trans unit.ge)
  have hu : scale ≤ divD scale T :=
    (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_le_mul_left _ hv)
  rw [bend,sum]
  exact add_pos_of_pos_of_nonneg (one_pos.trans_le (unit.ge.trans (Dyadic.le.mpr hu))) (nn _)

theorem bend_mono {a u d : ℝ} (ha : 0 ≤ a) (hua : a ≤ u) (hu : 1 ≤ u) (hd : 0 < d) :
    a + d / (a + d) ≤ u + d / (u + d) := by
  have hp := add_pos_of_nonneg_of_pos ha hd
  have hz := add_pos_of_nonneg_of_pos (ha.trans hua) hd
  have hh : d ≤ (a + d) * (u + d) := by
    exact (mul_one d).symm.trans_le (mul_le_mul (le_add_of_nonneg_left ha)
      (hu.trans (le_add_of_nonneg_right hd.le)) one_pos.le hp.le)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hua)]

theorem bend_le (ht : t.T ≤ val T) (hd : val d ≤ 1 - t.η) :
    val (bend T d) ≤ t.firstBid := by
  let a := divD scale T
  have he := sub_pos.mpr t.ew
  rw [bend,sum,Layout.firstBid,Layout.rebate,add_sub_assoc]
  refine le_trans ?_ (bend_mono (nn a) (inv_le ht) t.up.le he)
  apply add_le_add le_rfl
  rw [add_comm a d,add_comm (val a)]
  exact lower_of_pair hd le_rfl (nn _)

theorem upper_k (hs : t.firstBid < t.β)
    (ht : t.T ≤ val T) (hh : val T ≤ 1) (hd : val d ≤ 1 - t.η) :
    t.κ ≤ val (divU scale (bend T d)) :=
  ratio_upper unit.ge ((bend_le ht hd).trans hs.le) (bend_pos ht hh d)

end SPR.N9.SingleRatio
end
