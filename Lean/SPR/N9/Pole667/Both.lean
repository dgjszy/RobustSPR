import SPR.N9.Pole667.Price

/-!
# Removing the inner odd root in the two opposite directions
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

def score (t b : ℝ) := Real.log t + Real.log (M.pole-1-t) -
    Real.log (t+M.a₁) - Real.log (t+b) - Real.log (M.u₁-t)

theorem far_score :
    M.score M.r₁ M.b₁ + M.offset < M.tailPrice (M.pr M.m) (M.pr M.N) (M.pr M.W) := by
  have hs := shorter (M.rising M.aN M.Nδ) (M.rising M.aδ M.δm)
  have h₀ : M.pole-1-M.r₁ = M.pole-M.pr M.m := by unfold r₁; ring
  have h₁ : M.r₁+M.a₁ = M.pr M.m-M.pr M.h := by unfold r₁ a₁; ring
  have h₂ : M.r₁+M.b₁ = M.pr M.m-M.pr M.γ := by unfold r₁ b₁; ring
  have h₃ : M.u₁-M.r₁ = M.pr M.l-M.pr M.m := sub_sub_sub_cancel_right ..
  rw [score,h₀,h₁,h₂,h₃]
  unfold r₁ offset outside tailPrice gap at *
  linarith only [hs]

theorem earlier_score :
    M.tailPrice (M.pr M.y) (M.pr M.N) (M.pr M.W) < M.score M.x₁ M.b₁ + M.offset := by
  have hs := later (M.rising M.ay M.yN) (M.rising M.aN M.Nδ)
  have he := M.pole_rise (M.above M.gy) (M.rising M.ay M.ym)
  have h₀ : M.pole-1-M.x₁ = M.pole-M.pr M.y := by unfold x₁; ring
  have h₁ : M.x₁+M.a₁ = M.pr M.y-M.pr M.h := by unfold x₁ a₁; ring
  have h₂ : M.x₁+M.b₁ = M.pr M.y-M.pr M.γ := by unfold x₁ b₁; ring
  have h₃ : M.u₁-M.x₁ = M.pr M.l-M.pr M.y := sub_sub_sub_cancel_right ..
  rw [score,h₀,h₁,h₂,h₃,tailPrice,gap_symm (M.pr M.N),gap_symm (M.pr M.δ)]
  unfold x₁ outside gap at *
  linarith only [hs,he]

theorem xr : M.x₁ < M.r₁ := M.xpδ.trans M.pr₁

theorem first_score : M.score M.r₁ M.b₂ < M.score M.x₁ M.b₂ := by
  have hh := (M.far_score.trans M.back_y).trans M.earlier_score
  unfold score at *
  have he : M.b₂ ≤ M.b₁ := min_le_right _ _
  rcases he.eq_or_lt with h|h
  · rw [h]
    linarith only [hh]
  have hs := cross (neg_lt_neg h) (neg_lt.mpr (by linarith only [M.bp₂,M.xp₁])) M.xr
  simp only [gap,sub_neg_eq_add] at hs
  linarith only [hh,hs]

end
end SPR.N9.LastSeven.Face
