import SPR.N9.Tail667.Collect

/-!
# Dimensionless variables with the smaller second height in both orders
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)
open Scalar

def a₁ := 1 - M.pr M.h
def b₁ := 1 - M.pr M.γ
def b₂ := min M.a₁ M.b₁
def c₁ := 1 - M.pr M.w
def x₁ := M.pr M.y - 1
def p₁ := M.pr M.δ - 1
def r₁ := M.pr M.m - 1
def u₁ := M.pr M.l - 1
def s₁ := M.pr M.n - 1
def v₁ := M.pr M.q - 1
def I₁ := -M.pr M.i
def τ₁ := -M.pr M.d
def J₁ := 1 + M.I₁
def pole := M.pr M.z*M.pr M.W/M.horizon
def bulk := (M.pole-1-M.x₁)/(1+M.x₁)

theorem ap₁ : 0 < M.a₁ := sub_pos.mpr (M.before_one M.gh M.hj)
theorem au₁ : M.a₁ < 1 := sub_lt_self _ (M.above M.gh)
theorem bp₁ : 0 < M.b₁ := sub_pos.mpr (M.before_one M.gγ (M.γw.trans M.wj))
theorem bu₁ : M.b₁ < 1 := sub_lt_self _ (M.above M.gγ)
theorem cp₁ : 0 < M.c₁ := sub_pos.mpr (M.before_one M.gw M.wj)
theorem ca₁ : M.c₁ < M.a₁ := sub_lt_sub_left (M.rising M.ah M.hw) _
theorem cb₁ : M.c₁ < M.b₁ := sub_lt_sub_left (M.rising M.aγ M.γw) _
theorem cb₂ : M.c₁ < M.b₂ := lt_min M.ca₁ M.cb₁
theorem ba₂ : M.b₂ ≤ M.a₁ := min_le_left _ _
theorem bp₂ : 0 < M.b₂ := M.cp₁.trans M.cb₂
theorem bu₂ : M.b₂ < 1 := M.ba₂.trans_lt M.au₁
theorem xp₁ : 0 < M.x₁ := sub_pos.mpr (M.past M.jy)
theorem xpδ : M.x₁ < M.p₁ := sub_lt_sub_right (M.rising M.ay (M.yN.trans M.Nδ)) _
theorem pr₁ : M.p₁ < M.r₁ := sub_lt_sub_right (M.rising M.aδ M.δm) _
theorem ru₁ : M.r₁ < M.u₁ := sub_lt_sub_right (M.rising M.am M.ml) _
theorem uv₁ : M.u₁ < M.v₁ := sub_lt_sub_right (M.rising M.al M.lq) _
theorem vs₁ : M.v₁ < M.s₁ := sub_lt_sub_right (M.rising M.aq M.qn) _
theorem pu₁ : 0 < M.u₁ := ((M.xp₁.trans M.xpδ).trans M.pr₁).trans M.ru₁
theorem pv₁ : 0 < M.v₁ := M.pu₁.trans M.uv₁
theorem ppt : 0 < M.τ₁ := neg_pos.mpr (M.pr_neg M.ad M.dg)
theorem tI : M.τ₁ < M.I₁ := neg_lt_neg (M.rising M.ai M.id')
theorem Ip : 0 < M.I₁ := M.ppt.trans M.tI
theorem Jp : 1 < M.J₁ := lt_add_of_pos_right _ M.Ip

end
end SPR.N9.LastSeven.Face
