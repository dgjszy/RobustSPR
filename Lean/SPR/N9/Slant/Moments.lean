import SPR.N9.Slant.Cost

/-!
# Combining the common leading and inverse shares
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Axis

variable {B : Data} (F : Axis B)


theorem pp : 0 ≤ F.c₀ := div_nonneg (pos_p B 0) (sub_pos.mpr F.th').le

theorem totalP :
    F.c₀ * (1 - F.h * F.t) + p B 1 + p B 2 + p B 3 + p B 4 = 1 := by
  rw [F.constant]
  exact sum_p B

theorem slope : delta F.h F.n F.x =
    F.t * (-F.c₀ + p B 2 + (2 - F.h * F.t) * p B 3 + coeff F.h F.t * p B 4) := by
  rw [F.delta_eq]
  unfold ν β coeff
  linear_combination F.t * F.constant

theorem floor : -F.t ≤ (1 - F.h * F.t) * delta F.h F.n F.x := by
  have hh : 0 < 1 - F.h * F.t := sub_pos.mpr F.th'
  have he : 0 < coeff F.h F.t := by
    unfold coeff
    linarith only [hh,sq_nonneg (F.h * F.t)]
  have ha : 0 < 2 - F.h * F.t := by linarith only [hh]
  have hc : F.c₀ * (1 - F.h * F.t) ≤ 1 := by
    linarith only [F.totalP,pos_p B 1,pos_p B 2,pos_p B 3,pos_p B 4]
  have hz := add_nonneg (add_nonneg (pos_p B 2) (mul_nonneg ha.le (pos_p B 3)))
    (mul_nonneg he.le (pos_p B 4))
  rw [F.slope]
  linarith only [mul_le_mul_of_nonneg_left hc F.tp.le,mul_nonneg (mul_pos hh F.tp).le hz]

theorem price_pos : 0 < priceD F.h F.t := by
  unfold priceD
  linarith only [sq_nonneg (1 - F.h * F.t),F.th']

end Axis

end
end SPR.N9.Slant

