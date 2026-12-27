import SPR.N9.End667.Three

/-!
# The exact scaling factor of the remaining third-root price
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

def projectedPrice :=
    gap (M.pr M.h) 1 - gap (M.pr M.d) (M.pr M.h) +
    gap (M.pr M.d) (M.pr M.q) - gap 1 (M.pr M.q) +
    gap 1 (M.pr M.n) - gap (M.pr M.d) (M.pr M.n)

theorem price_eq :
    M.onePrice = M.projectedPrice + gap (M.pr M.d) M.horizon - gap 1 M.horizon := by
  have ht := M.log_top M.aj
  rw [M.pr_j] at ht
  unfold onePrice projectedPrice
  rw [M.log_gap M.ah M.aj M.hj.ne,M.log_gap M.ad M.ah (M.dg.trans M.gh).ne,
    M.log_gap M.ad M.aq (M.dg.trans M.gq).ne,M.log_gap M.aj M.aq M.jq.ne,
    M.log_gap M.aj M.an M.jn.ne,M.log_gap M.ad M.an (M.dg.trans M.gn).ne,M.pr_j]
  linarith only [ht,M.log_top M.ad]

theorem pr_height :
    Positive ((1-M.pr M.h)*(M.pr M.q-M.pr M.d)*(M.pr M.n-1)/
      ((M.pr M.h-M.pr M.d)*(M.pr M.q-1)*(M.pr M.n-M.pr M.d))) M.projectedPrice := by
  have h₁ := ((Positive.of_lt (M.before_one M.gh M.hj)).mul
    (Positive.of_lt (M.rising M.ad (M.dg.trans M.gq)))).mul (Positive.of_lt (M.past M.jn))
  have h₂ := ((Positive.of_lt (M.rising M.ad (M.dg.trans M.gh))).mul
    (Positive.of_lt (M.past M.jq))).mul (Positive.of_lt (M.rising M.ad (M.dg.trans M.gn)))
  refine ⟨(h₁.div h₂).pos,?_⟩
  rw [(h₁.div h₂).log,projectedPrice]
  ring

theorem pr_height_low :
    3/4*(M.horizon-1)/(M.horizon-M.pr M.d) <
    (1-M.pr M.h)*(M.pr M.q-M.pr M.d)*(M.pr M.n-1)/
      ((M.pr M.h-M.pr M.d)*(M.pr M.q-1)*(M.pr M.n-M.pr M.d)) := by
  apply (((Positive.of_pos (by norm_num : (0 : ℝ) < 3/4)).mul
    (Positive.of_lt M.horizon_gt)).div (Positive.of_lt (M.under M.ad))).lt M.pr_height
  linarith only [M.price_eq,M.slope_price]

theorem pr_height_far :
    (M.horizon-1)*(M.pr M.n-M.pr M.d)/
      ((M.horizon-M.pr M.d)*(M.horizon-M.pr M.n)) <
    (1-M.pr M.h)*(M.pr M.q-M.pr M.d)*(M.pr M.n-1)/
      ((M.pr M.h-M.pr M.d)*(M.pr M.q-1)*(M.pr M.n-M.pr M.d)) := by
  apply (((Positive.of_lt M.horizon_gt).mul
    (Positive.of_lt (M.rising M.ad (M.dg.trans M.gn)))).div
    ((Positive.of_lt (M.under M.ad)).mul (Positive.of_lt (M.under M.an)))).lt M.pr_height
  have he := M.end_price
  rw [M.log_gap M.ad M.an (M.dg.trans M.gn).ne] at he
  linarith only [M.price_eq,he,M.log_top M.an]

end
end SPR.N9.LastSeven.Face
