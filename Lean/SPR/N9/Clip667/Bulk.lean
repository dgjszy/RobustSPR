import SPR.N9.Clip667.Two

/-!
# Charging the lost odd width to the original excess above the clipped height
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)
open Scalar

theorem second_pole :
    (1+M.u₁)*(1+M.x₁)*(M.I₁/M.τ₁)*(M.pr M.w/M.pr M.γ) < M.outer := by
  have ht := ((M.base_cost.mul (Positive.of_pos (M.above M.gw))).div
    (Positive.of_pos (M.above M.gγ)))
  have hs := ((ht.mul (Positive.of_pos M.Ip)).div (Positive.of_pos M.ppt)).lt
    (Positive.of_pos M.on') M.prices.2
  simp only [u₁,x₁,add_sub_cancel]
  have he : M.pr M.l*M.pr M.y < M.pr M.n*M.pr M.y*M.pr M.m/M.pr M.δ := by
    rw [lt_div_iff₀ (M.above M.gδ)]
    exact mul_lt_mul (mul_lt_mul_of_pos_right (M.rising M.al (M.lq.trans M.qn))
      (M.above M.gy)) M.prN.le (M.above M.gδ) (mul_pos (M.above M.gn) (M.above M.gy)).le
  apply lt_trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he
    (div_pos M.Ip M.ppt)) (div_pos (M.above M.gw) (M.above M.gγ)))
  convert hs using 1 <;> ring

theorem outer_gap : M.outer - M.pole < M.r₁ + M.b₁ := by
  have ht := M.rising M.aW M.Wo
  have hz := M.under M.az
  have he : M.outer - M.pole < M.pr M.o-M.pr M.W := by
    rw [outer,pole,← sub_div,div_lt_iff₀ M.hor]
    linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hz)]
  unfold r₁ b₁
  linarith only [he,M.odd_project,M.rising M.aN (M.Nδ.trans M.δm),M.rising M.aγ M.γL]

theorem clip_gap : 1+(M.b₁-M.b₂) < M.pr M.w/M.pr M.γ := by
  rw [lt_div_iff₀ (M.above M.gγ)]
  have hm := mul_nonneg (sub_nonneg.mpr (show M.b₂ ≤ M.b₁ from min_le_right _ _)) M.bp₁.le
  have he := M.cb₂
  unfold b₁ c₁ at *
  linarith only [he,hm]

theorem bulk_eq : M.pole = (1+M.x₁)*(1+M.bulk) := by
  have hp := add_pos zero_lt_one M.xp₁
  unfold bulk
  field_simp
  ring

end
end SPR.N9.LastSeven.Face
