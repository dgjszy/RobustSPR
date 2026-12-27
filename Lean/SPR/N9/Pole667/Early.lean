import SPR.N9.Pole667.Both

/-!
# The remaining displacement at w and the exact residual height
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem wpole : M.pr M.w < M.pole := (M.rising M.aw M.wm).trans M.pr_m

theorem move_w :
    gap (M.pr M.w) M.pole + gap (M.pr M.w) (M.pr M.o) <
    Real.log (M.pole-1+M.c₁+M.p₁+M.b₁) + gap (M.pr M.w) (M.pr M.W) := by
  have hw := M.wpole.trans M.pole_W
  have ho := M.rising M.aW M.Wo
  have h₀ := sub_pos.mpr M.wpole
  have h₁ := sub_pos.mpr (hw.trans ho)
  have hh : M.pr M.o-M.pr M.W < M.p₁+M.b₁ := by
    unfold p₁ b₁
    linarith only [M.odd_project,M.rising M.aN M.Nδ,M.rising M.aγ M.γL]
  have hi : (M.pole-M.pr M.w)*(M.pr M.o-M.pr M.w) <
      (M.pole-1+M.c₁+M.p₁+M.b₁)*(M.pr M.W-M.pr M.w) := by
    unfold c₁
    linarith only [mul_pos (sub_pos.mpr ho) (sub_pos.mpr M.pole_W),
      mul_lt_mul_of_pos_right hh (sub_pos.mpr hw)]
  have hj := pos_of_mul_pos_left ((mul_pos h₀ h₁).trans hi) (sub_pos.mpr hw).le
  exact ((Tag.up M.wpole).mul (Tag.up (hw.trans ho))).compare
    ((Tag.same hj).mul (Tag.up hw)) (mul_pos h₀ h₁) hi

def earlyScore :=
    Real.log M.c₁ + Real.log (M.pole-1+M.c₁+M.p₁+M.b₁) -
    Real.log (M.a₁-M.c₁) - Real.log (M.u₁+M.c₁) - Real.log (M.p₁+M.c₁)

theorem second_score : M.score M.r₁ M.b₁ < M.earlyScore := by
  have hh := M.far_score.trans M.back_w
  have he := M.pole_rise (M.above M.gw) (M.rising M.aw M.wm)
  have hd := shorter (M.rising M.aγ M.γL) (M.rising M.aL M.Lw)
  have ht := M.move_w
  have h₁ : M.a₁-M.c₁ = M.pr M.w-M.pr M.h := by unfold a₁ c₁; ring
  have h₂ : M.u₁+M.c₁ = M.pr M.l-M.pr M.w := by unfold u₁ c₁; ring
  have h₃ : M.p₁+M.c₁ = M.pr M.δ-M.pr M.w := by unfold p₁ c₁; ring
  rw [tailPrice,gap_symm 1,gap_symm (M.pr M.δ)] at hh
  rw [earlyScore,h₁,h₂,h₃]
  unfold outside gap c₁ at *
  linarith only [hh,he,hd,ht]

end
end SPR.N9.LastSeven.Face
