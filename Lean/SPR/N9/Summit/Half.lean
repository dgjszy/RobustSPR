import SPR.N9.Summit.Gain
import SPR.N9.Summit.Prices
import SPR.N9.Summit.Close

/-!
# Half-height at the fourth true upper odd root from a single descent
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

/-- This requires neither a fourth same-corner contact nor any gain in reverse. -/
def scene : Summit.Scene :=
  ⟨L.tipPanel,L.atTip.Y L.σ,(L.atTip.inc L.sigma_s).le,L.tip_rise,L.inv_tip,L.odd_tip,
    L.tip_second,L.tip_third,L.tip_fourth⟩

theorem half_tip : 1 + L.Y L.W₄ ≤ 2 * L.Y L.h := by
  have h : 1 / 2 ≤ (L.Y L.h - L.Y L.W₄) / (1 - L.Y L.W₄) := L.scene.half
  rw [le_div_iff₀ (show 0 < 1 - L.Y L.W₄ from L.atTip.wp)] at h
  change 1 / 2 * (1 - L.Y L.W₄) ≤ L.Y L.h - L.Y L.W₄ at h
  linarith only [h]

/-- A statement entirely in physical distances, including the boundary value. -/
theorem half_physical : 1 / (L.A - L.a) + 1 / (L.W₄ - L.a) ≤ 2 * (1 / (L.h - L.a)) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr L.aA)
  rw [mul_add,mul_one_div,mul_one_div,div_self (sub_pos.mpr L.aA).ne',
    mul_left_comm,mul_one_div]
  exact L.half_tip

end
end SPR.N9.Bend.Fan
