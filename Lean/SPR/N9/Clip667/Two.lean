import SPR.N9.Clip667.Widths

/-!
# Two lower prices for the very same projected exterior product
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)
open Scalar

def outer := M.pr M.z*M.pr M.o/M.horizon

theorem prices :
    Real.log (M.pr M.n) + Real.log (M.pr M.y) + Real.log (M.pr M.m) -
      Real.log (M.pr M.δ) + Real.log (M.pr M.w) - Real.log (M.pr M.γ) <
    Real.log M.pole ∧
    Real.log (M.pr M.n) + Real.log (M.pr M.y) + Real.log (M.pr M.m) -
      Real.log (M.pr M.δ) + Real.log (M.pr M.w) - Real.log (M.pr M.γ) +
      Real.log M.I₁ - Real.log M.τ₁ < Real.log M.outer := by
  have hk : M.fee M.B < M.fee M.k := step_right M.ag M.gB M.Bk
  have hl : M.fee M.L < M.fee M.w := step_right M.ag M.gL M.Lw
  have hh := M.credit_full
  have ht := M.upper_funds
  unfold credit at *
  simp only [M.log_pr M.gw,M.log_pr M.gy,M.log_pr M.gm,M.log_pr M.gγ,M.log_pr M.gL,
    M.log_pr M.gj,M.log_pr M.gδ,M.log_pr M.gz,M.log_pr M.go',M.log_pr M.gn,
    M.log_pr M.gB,M.log_pr M.gk,M.log_pr M.gW,M.log_neg_pr M.ad M.dg,M.log_neg_pr M.ai M.ig,
    M.pr_j,Real.log_one] at hh ht hk hl
  have hz := M.above M.gz
  have hw := M.above M.gW
  have ho := M.above M.go'
  rw [pole,outer,Real.log_div (mul_pos hz hw).ne' M.hor.ne',
    Real.log_div (mul_pos hz ho).ne' M.hor.ne',Real.log_mul hz.ne' hw.ne',
    Real.log_mul hz.ne' ho.ne',I₁,τ₁]
  constructor <;> linarith only [hh,ht,hk,hl]

theorem pn : 0 < M.pole :=
  div_pos (mul_pos (M.above M.gz) (M.above M.gW)) M.hor

theorem on' : 0 < M.outer :=
  div_pos (mul_pos (M.above M.gz) (M.above M.go')) M.hor

theorem prN : M.pr M.δ < M.pr M.m := M.rising M.aδ M.δm

theorem base_cost :
    Positive (M.pr M.n*M.pr M.y*M.pr M.m/M.pr M.δ)
      (Real.log (M.pr M.n) + Real.log (M.pr M.y) + Real.log (M.pr M.m) -
        Real.log (M.pr M.δ)) :=
  (((Positive.of_pos (M.above M.gn)).mul (Positive.of_pos (M.above M.gy))).mul
    (Positive.of_pos (M.above M.gm))).div (Positive.of_pos (M.above M.gδ))

theorem first_pole :
    (1+M.u₁)*(1+M.x₁)*(1+M.r₁)/(1+M.p₁) < M.pole := by
  have he := Real.log_lt_log (M.above M.gγ) (M.rising M.aγ M.γw)
  have ht := M.base_cost.lt (Positive.of_pos M.pn) (by linarith only [he,M.prices.1])
  simp only [u₁,x₁,r₁,p₁,add_sub_cancel]
  apply lt_trans _ ht
  apply div_lt_div_of_pos_right _ (M.above M.gδ)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (M.rising M.al (M.lq.trans M.qn)) (M.above M.gy)) (M.above M.gm)

end
end SPR.N9.LastSeven.Face
