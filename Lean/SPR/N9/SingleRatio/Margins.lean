import SPR.N9.SingleRatio.Late
import SPR.N9.SingleBill.Budget

/-!
# Remaining contribution of the late comparison
-/

noncomputable section
namespace SPR.N9.SingleRatio
open Dyadic SingleCalc SingleScale SingleBill WindowProof
variable {t : Layout} {g R c e x i X p m z b : ℕ}

theorem late_again (hp : val p ≤ t.premium) (hi : val i ≤ t.I) (hX : t.X ≤ val X)
    (hg : val g ≤ t.s) (hr : t.r ≤ val R) (hc : val c ≤ t.c)
    (he : val e ≤ t.η) (hx : val x ≤ t.X) :
    val (divD (mulD (pre p (i - X) g) (leading x R c)) (compU e x)) ≤ t.xFee := by
  have hn := sub_pos.mpr ((mul_lt_mul_of_pos_right (t.eb.trans t.bc) t.Xp).trans (cX t))
  have h₁ := prod_lower (prod_lower hp (diff_lower hi hX t.XI.le)) hg
  exact (ratio_lower (prod_lower h₁ (leading_le hr hc hx (cX t)))
    (diff_upper unit.ge (prod_lower he hx)) hn).trans (cancel t)

theorem reserve_le (u : Budget t) (h : t.Outer)
    (hm : t.μ ≤ val m) (hb : val b ≤ t.baseFee) :
    val (inc (5 * m) b / 6) ≤ t.Z := by
  have hp : (1 - 6 * t.Z) * val b ≤ val (5 * m) := by
    rw [times]
    norm_num
    rcases le_total (1 - 6 * t.Z) 0 with hh|hh
    · exact (mul_nonpos_of_nonpos_of_nonneg hh (nn _)).trans (by have := nn m; positivity)
    exact ((mul_le_mul_of_nonneg_left hb hh).trans (u.reserve h).le).trans
      (mul_le_mul_of_nonneg_left hm (by norm_num))
  have hh := inc_le (by have := t.Zp; positivity) hp
  refine (cut_down 6 _).trans ?_
  norm_num
  linarith only [hh]

theorem extra_le (u : Budget t) (hp : val p ≤ unitCost t) (hz : val z ≤ t.Z)
    (hi : val i ≤ t.I) (hX : t.X ≤ val X) (hm : t.μ ≤ val m) :
    val (divD (pre p z (i - X)) m) ≤ t.D - t.X := by
  refine (ratio_lower (prod_lower (prod_lower hp hz) (diff_lower hi hX t.XI.le))
    hm t.mp).trans ?_
  rw [div_le_iff₀ t.mp]
  have hh := u.late
  unfold Layout.paid at hh
  unfold unitCost
  linarith only [hh]

end SPR.N9.SingleRatio
end
