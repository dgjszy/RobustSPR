import SPR.N9.Clip667.Names

/-!
# The transported upper-root width comparison and the lower height
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)
open Scalar

theorem ev₂ : (M.s₁-M.p₁)*(1-M.b₂+M.p₁+M.J₁) < (1-M.b₂)*(1-M.b₂+M.J₁-1) := by
  have h₁ := M.above M.gk
  have h₂ := M.rising M.ak M.kγ
  have he := even_left h₁ h₂ M.Ip (M.rising M.aγ M.γδ) (M.rising M.aδ M.δn)
    (by simpa only [I₁,← sub_eq_add_neg] using M.pr_even)
  apply even_up (h₁.trans h₂)
    (show M.pr M.γ ≤ 1-M.b₂ from by
      have hs : M.b₂ ≤ M.b₁ := min_le_right _ _
      unfold b₁ at hs
      linarith only [hs]) M.Jp (M.xp₁.trans M.xpδ)
  unfold s₁ p₁ J₁
  linarith only [he]

theorem edge_bounds :
    M.s₁-M.p₁ < 1-M.b₂ ∧
    (M.u₁-M.p₁)*(M.u₁+M.J₁) < (1-M.b₂)*(1-M.b₂+M.J₁-1) ∧
    (M.u₁-M.r₁)*(1-M.b₂+M.r₁+M.J₁) < (1-M.b₂)*(1-M.b₂+M.J₁-1) :=
  from_width (sub_pos.mpr M.bu₂) M.Jp (M.xp₁.trans M.xpδ) M.pr₁ M.ru₁
    (M.uv₁.trans M.vs₁) M.ev₂

theorem min_height :
    (3/7+3/4*(1+M.u₁))*M.u₁*(1-M.a₁) < M.a₁*(1+M.u₁)^2 := by
  have hh := lt_add_of_pos_right (1 : ℝ) M.ppt
  have h₀ := sub_pos.mpr (M.under M.an)
  have hs : M.s₁ < 1+M.u₁ := by
    linarith only [M.edge_bounds.1,M.pr₁,M.ru₁,M.bp₂]
  apply simplify_height M.ap₁ M.au₁ M.pu₁ M.uv₁ M.vs₁ hs
  apply height_full M.ap₁ hh M.au₁ M.pv₁ M.vs₁ h₀
  · unfold a₁ v₁ s₁ τ₁
    convert M.pr_height_low using 1 <;> ring
  unfold a₁ v₁ s₁ τ₁
  convert M.pr_height_far using 1 <;> ring

theorem boost : (M.a₁+M.J₁*M.u₁)*M.τ₁ < (1+M.u₁)*M.a₁*M.I₁ := by
  unfold a₁ J₁ u₁ τ₁ I₁
  linarith only [M.pr_gain]

end
end SPR.N9.LastSeven.Face
