import SPR.N9.EndProduct.Transfer

/-!
# The two upper exterior factors pay for the lower even root
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem loss_complement :
    (1-M.loss)*((M.d-M.a)*(M.g-M.i)) = (M.i-M.a)*(M.g-M.d) := by
  linarith only [M.loss_eq]

theorem upper_cost : M.fee M.d - M.fee M.i + M.fee M.o < M.fee M.W := by
  have hs : (1-M.loss)*((M.W-M.a)*(M.o-M.g)) < (M.o-M.a)*(M.W-M.g) := by
    linarith only [M.transferred]
  have hh := mul_lt_mul_of_pos_left hs
    (mul_pos (sub_pos.mpr M.ad) (sub_pos.mpr M.ig))
  rw [← mul_assoc,mul_comm _ (1-M.loss),M.loss_complement] at hh
  have h₁ := ((Tag.up M.ai).mul (Tag.up M.dg)).mul ((Tag.up M.aW).mul (Tag.up M.go'))
  have h₂ := ((Tag.up M.ad).mul (Tag.up M.ig)).mul
    ((Tag.up (M.aW.trans M.Wo)).mul (Tag.up M.gW))
  have hp := mul_pos (mul_pos (sub_pos.mpr M.ai) (sub_pos.mpr M.dg))
    (mul_pos (sub_pos.mpr M.aW) (sub_pos.mpr M.go'))
  simp only [M.charge,gap_symm M.g M.d,gap_symm M.g M.i]
  linarith only [h₁.compare h₂ hp hh]

theorem upper_funds :
    M.credit + M.fee M.k - M.fee M.B + M.fee M.n < M.fee M.z + M.fee M.W := by
  unfold credit
  linarith only [M.upper_cost]

theorem upper_product :
    M.fee M.n < M.fee M.z + M.fee M.W := by
  have hk : M.fee M.B < M.fee M.k := step_right M.ag M.gB M.Bk
  linarith only [M.credit_pos,M.upper_funds,hk]

end
end SPR.N9.LastSeven.Face
