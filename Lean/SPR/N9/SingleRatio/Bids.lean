import SPR.N9.SingleRatio.Bend

/-!
# Floors for both true bids in the fifth - contact comparison

The second estimate retains the fraction (1−Z) / (1−M) with a single
factor 1 / κ. No additional inverse frequency occurs.
-/

noncomputable section
namespace SPR.N9.SingleRatio
open SingleScale Dyadic SingleCalc WindowProof
variable {t : Layout} {F i T d k m D : ℕ}

theorem first_bid (hf : val F ≤ t.cross) (hi : val i ≤ t.I)
    (ht : t.T ≤ val T) (hd : val d ≤ 1 - t.η) (hu : t.adjusted ≤ val D) :
    val (divD (mulD F (Dyadic.hi scale (mulD i (bend T d)))) D) ≤ t.fifthPrice := by
  have hp : 1 ≤ t.I * t.firstBid := by
    rw [Layout.I,one_div,mul_comm,← div_eq_mul_inv]
    exact (one_le_div (one_pos.trans t.wi)).mpr
      (t.iu.le.trans (le_add_of_nonneg_right t.rebate_pos.le))
  have hh := lower_hi (unit.le.trans hp) (prod_lower hi (bend_le ht hd))
  exact ratio_lower (prod_lower hf (hh.trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) t.Ip.le))) hu t.adjusted_pos

theorem last_bid (hf : val F ≤ t.cross) (hi : val i ≤ t.I) (hk : t.κ ≤ val k)
    (hm : val m ≤ t.M) (hu : t.adjusted ≤ val D) :
    val (divD (mulD F i) (post k (scale - m) D)) * (1 - t.Z) ≤ t.fifthPrice := by
  have hx := sub_pos.mpr t.M1
  have hy := t.adjusted_pos
  have he := prod_upper (prod_upper hk (diff_upper unit.ge hm) hx.le) hu hy.le
  have hh := ratio_lower (prod_lower hf hi) he (mul_pos (mul_pos t.kp hx) hy)
  have hid : t.cross * t.I / (t.κ * (1 - t.M) * t.adjusted) * (1 - t.Z) =
      t.cross * (t.I * t.lastBid) / t.adjusted := by
    have hb := t.βp
    rw [Layout.κ,Layout.lastBid]
    field_simp
  refine (mul_le_mul_of_nonneg_right hh (sub_pos.mpr t.Z1).le).trans ?_
  rw [hid,Layout.fifthPrice]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_max_right _ _) t.Ip.le) t.cross_pos.le) hy.le

end SPR.N9.SingleRatio
end
