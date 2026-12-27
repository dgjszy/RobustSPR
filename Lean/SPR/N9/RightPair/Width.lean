import SPR.N9.RightPair.Factor

/-!
# The cubic coefficient of the physical gap controls the far pole
-/
namespace SPR.N9.RightPair
noncomputable section

open Polynomial

variable {η ξ B K L N W c z : ℝ}

/-- The common leading coefficient has been divided out. -/
def gap (η ξ B K L N W c : ℝ) :=
  (X-C ξ)*(X-C K)*(X-C N)*(X-C W) + C c*((X-C η)*(X-C B)*(X-C L))

theorem third :
    (gap η ξ B K L N W c).coeff 3 = c-(ξ+K+N+W) := by
  unfold gap
  simp only [coeff_add,coeff_C_mul,coeff_mul_X_sub_C]
  norm_num [coeff_X]
  ring

theorem high (hk : 0 < K) (hx : 0 < ξ)
    (h : 0 ≤ (gap η ξ B K L N W c).coeff 3) : N+W < c := by
  rw [third] at h
  linarith only [h,hk,hx]

private theorem core (hN : 0 < N) (hn : N < W) (hz : W < z) (he : z ≤ 2*W)
    (hc : N+W < c) (hb : B < N) (hk : 0 < K) :
    (z-K)*(z-W) < c*(z-B) := by
  have hy := sub_pos.mpr (hn.trans hz)
  have hp := add_pos hN (hN.trans hn)
  calc
    _ < z*(z-W) := mul_lt_mul_of_pos_right (sub_lt_self _ hk) (sub_pos.mpr hz)
    _ < (N+W)*(z-N) := by
      linarith only [mul_pos hN (sub_pos.mpr hn),mul_nonneg hy.le (sub_nonneg.mpr he)]
    _ < _ := (mul_lt_mul_of_pos_right hc hy).trans
      (mul_lt_mul_of_pos_left (sub_lt_sub_left hb _) (hp.trans hc))

/-- Beyond W the shifted upper odd axis cannot dominate the magnitude
of the cubic lower odd axis until strictly after twice W. -/
theorem distant (hη : η < ξ) (hx : 0 < ξ) (hK : ξ < K) (hb : B < N)
    (hk : K < N) (hl : L < N) (hn : N < W) (hz : W < z)
    (h : 0 ≤ (gap η ξ B K L N W c).coeff 3)
    (hgt : c*((z-η)*(z-B)*(z-L)) < (z-ξ)*(z-K)*(z-N)*(z-W)) :
    2*W < z := by
  by_contra! he
  have hN := hx.trans (hK.trans hk)
  have hc := high (hx.trans hK) hx h
  have hu := core hN hn hz he hc hb (hx.trans hK)
  have hv := hn.trans hz
  have hp := sub_pos.mpr (hK.trans (hk.trans hv))
  have ha := sub_pos.mpr hv
  have hw := mul_lt_mul_of_pos_left hu (mul_pos hp ha)
  have hs := mul_lt_mul_of_pos_right
    (mul_lt_mul (sub_lt_sub_left hη z) (sub_lt_sub_left hl z).le ha
      (hp.trans (sub_lt_sub_left hη z)).le)
    (mul_pos ((add_pos hN (hN.trans hn)).trans hc) (sub_pos.mpr (hb.trans hv)))
  linarith only [hgt,hw,hs]

end
end SPR.N9.RightPair
