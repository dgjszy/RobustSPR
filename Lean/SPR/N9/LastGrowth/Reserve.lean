import SPR.N9.LastGrowth.Prices

/-!
# The actual third-root cost with the two exterior poles unaltered
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem gL : M.g < M.L := M.gh.trans M.hL
theorem gw' : M.g < M.w := M.gL.trans M.Lw
theorem gγ : M.g < M.γ := M.gk.trans M.kγ
theorem gδ : M.g < M.δ := M.gy.trans (M.yN.trans M.Nδ)
theorem gN : M.g < M.N := M.gy.trans M.yN
theorem gW : M.g < M.W := M.gn.trans M.nW
theorem go' : M.g < M.o := M.gW.trans M.Wo
theorem gz : M.g < M.z := M.gn.trans M.nz
theorem ad : M.a < M.d := M.af.trans M.fd
theorem id' : M.i < M.d := M.iA.trans (M.Af.trans M.fd)

def credit := M.fee M.z + M.fee M.o - M.fee M.n +
    M.fee M.d - M.fee M.i + M.fee M.B - M.fee M.k

theorem credit_full :
    2*M.fee M.w + M.fee M.y + M.fee M.m -
      (M.fee M.γ+M.fee M.L+M.fee M.j+M.fee M.δ) < M.credit := by
  unfold credit
  linarith only [M.reserve]

theorem credit_pos : 0 < M.credit := by
  have h₁ := step_right M.ag M.gL M.Lw
  have h₂ := step_right M.ag M.gγ (M.γL.trans M.Lw)
  have h₃ := step_right M.ag M.gj M.jy
  have h₄ := step_right M.ag M.gδ M.δm
  have he := M.credit_full
  unfold fee at *
  linarith only [h₁,h₂,h₃,h₄,he]

theorem tight_pair :
    M.fee M.i - M.fee M.d < M.fee M.z + M.fee M.o - M.fee M.n := by
  have ht := M.credit_pos
  unfold credit fee at *
  linarith only [ht,step_right M.ag M.gB M.Bk]

end
end SPR.N9.LastSeven.Face
