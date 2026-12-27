import SPR.N8.Twin.Edge
import SPR.N8.Twin.Cover

/-!
# The price and the possible displacement of the late pair
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

namespace Region

variable (R : Region)

theorem reserve (hx : R.x ≤ 1 / 32) :
    22 / 5 * R.x ^ 2 ≤ 53 / 128 * (1 - R.s) ^ 2 + (R.s - 2 / 5) * (R.v - R.s) := by
  have h := R.slope hx
  rcases le_total R.s (2/5) with hs|hs
  · have ht := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr R.vl'.le)
    linarith only [h,hx,hs,ht,mul_nonneg R.sp.le (sub_nonneg.mpr R.sl.le)]
  have hv : 0 ≤ R.v-R.s := by
    linarith only [R.near,mul_le_mul_of_nonneg_right hs R.xp.le,h,R.xp]
  rcases le_total R.s (3/4) with ht|ht
  · linarith only [h,hx,mul_nonneg (sub_nonneg.mpr hs) hv,
      sq_nonneg (3/4-R.s),ht]
  · have hk : R.x ≤ R.v-R.s := by
      linarith only [R.near,mul_le_mul_of_nonneg_right ht R.xp.le,h,R.xp]
    linarith only [h,mul_nonneg (sub_nonneg.mpr ht) hv,hk,R.xp,sq_nonneg (1-R.s)]

theorem near_zero (hx : R.x ≤ 1 / 32) : R.price + R.e ≤ 1 := by
  have hm : max 0 (2-(R.x^2+R.p+R.v)) ≤ 2-R.v :=
    max_le (by linarith only [R.vl']) (by linarith only [sq_nonneg R.x,R.pp])
  unfold price
  linarith only [R.reserve hx,R.extra,R.small_cost hx,mul_le_mul_of_nonneg_left hm R.sp.le]

/-- A single comparison, independent of which of the two final blocks occurs. -/
theorem comparison : R.price + R.e ≤ 1 := by
  rcases le_total R.x (1/32) with hx|hx
  · exact R.near_zero hx
  by_cases he : 0 < R.e
  · exact Test.covered R true (by simp [he]) (by norm_num; linarith only [hx])
  · exact Test.covered R false (by simp [he]) hx

end Region

end
end SPR.N8.Twin
