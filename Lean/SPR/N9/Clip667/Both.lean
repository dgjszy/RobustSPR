import SPR.N9.Clip667.Bulk

/-!
# The two bounds on a single effective pole with no height-order split
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)
open Scalar

theorem bulk_first : M.u₁+M.r₁-M.p₁ < M.bulk := by
  have hh := M.first_pole
  rw [M.bulk_eq,div_lt_iff₀ (add_pos zero_lt_one (M.xp₁.trans M.xpδ))] at hh
  have ht := add_pos zero_lt_one M.xp₁
  apply lt_of_mul_lt_mul_left _ ht.le
  apply lt_of_mul_lt_mul_right _ (add_pos zero_lt_one (M.xp₁.trans M.xpδ)).le
  linarith only [hh,mul_pos ht (mul_pos (sub_pos.mpr M.pr₁)
    (sub_pos.mpr (M.pr₁.trans M.ru₁)))]

theorem bulk_gt : M.u₁ < M.bulk := by
  linarith only [M.bulk_first,M.pr₁]

theorem bulk_second : M.J₁*M.u₁ < M.a₁*(M.bulk+M.r₁+M.b₂) := by
  have h₀ := add_pos zero_lt_one M.pu₁
  have hx := add_pos zero_lt_one M.xp₁
  have ht := M.second_pole
  have hm := mul_pos (mul_pos h₀ hx) (div_pos M.Ip M.ppt)
  have hb := sub_nonneg.mpr (show M.b₂ ≤ M.b₁ from min_le_right _ _)
  have hw := M.clip_gap
  have hh := (mul_lt_mul_of_pos_left hw hm).trans ht
  have hi : 1 < M.I₁/M.τ₁ := (one_lt_div M.ppt).mpr M.tI
  have hk : 1 < (1+M.u₁)*(1+M.x₁)*(M.I₁/M.τ₁) := by
    have hu := one_lt_mul_of_lt_of_le (lt_add_of_pos_right (1 : ℝ) M.pu₁)
      (le_add_of_nonneg_right M.xp₁.le)
    exact one_lt_mul_of_lt_of_le hu hi.le
  have he := mul_nonneg (sub_nonneg.mpr hk.le) hb
  have hr := M.xp₁.trans (M.xpδ.trans M.pr₁)
  have hz : (1+M.u₁)*(1+M.x₁)*(M.I₁/M.τ₁) <
      (1+M.x₁)*(1+M.bulk+M.r₁+M.b₂) := by
    linarith only [hh,he,M.outer_gap,M.bulk_eq,mul_pos M.xp₁ (add_pos hr M.bp₂)]
  rw [mul_comm (1+M.u₁),mul_assoc] at hz
  have hq := lt_of_mul_lt_mul_left hz hx.le
  rw [← mul_div_assoc,div_lt_iff₀ M.ppt] at hq
  apply lt_of_mul_lt_mul_right _ M.ppt.le
  linarith only [M.boost,mul_lt_mul_of_pos_left hq M.ap₁]

end
end SPR.N9.LastSeven.Face
