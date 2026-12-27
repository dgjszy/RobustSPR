import SPR.N9.TerminalDrop.Ordinary

/-!
# The same positive price and derivative at the last row
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Fourth Filter Topology

theorem jq : M.j < M.q := M.jp.trans M.pq
theorem dy : M.d < M.y := M.dx.trans
  (M.xk.trans (M.kY.trans (M.Yγ.trans (M.γn.trans M.ny))))

def negBill (t : ℝ) := -(M.Vw.eval t*M.paidWidth.eval t)
def topPrice (t : ℝ) := M.upperSheet.eval (t+M.zero)

theorem close_eval (t : ℝ) : M.topPrice t + M.negBill t =
    (M.D.Q false true).eval (t+M.zero) := by
  simp only [topPrice,upperSheet,negBill,paidWidth,Vw,taylor_eval,
    Data.Q,Data.W,eval_add,eval_mul,eval_sub]
  ring

theorem close_zero : M.topPrice M.q + M.negBill M.q = 0 := by
  rw [M.close_eval,q,sub_add_cancel]
  exact M.sevenH.zero _ _ (by decide) (by decide)

theorem close_min : IsLocalMin (fun t => M.topPrice t + M.negBill t) M.q := by
  filter_upwards [lt_mem_nhds M.qp] with t ht
  change M.topPrice M.q + M.negBill M.q ≤ M.topPrice t + M.negBill t
  rw [M.close_zero,M.close_eval]
  exact (M.ok.sheet false true).nonneg _ (add_pos ht M.pos).le

theorem close_pos : 0 < M.topPrice M.q := by
  rw [topPrice,q,sub_add_cancel]
  exact M.upper_positive M.sevenH

theorem terminal_rate_line {u t : ℝ} (h : u < t) :
    Rate t (fun z => z-u) (1/(t-u)) := by
  unfold Rate
  rw [mul_one_div,div_self (sub_pos.mpr h).ne']
  exact (hasDerivAt_id' _).sub_const u

theorem weak_rate : Rate M.q M.negBill
    (1/(M.q-M.c)+1/(M.q-M.d)+1/(M.q-M.j)+Middle.slope M.paidWidth M.q) := by
  have hd := M.dy.trans M.yq
  have hr := ((Rate.constant (-M.lo)).mul (((terminal_rate_line (M.cd.trans hd)).mul
    (terminal_rate_line hd)).mul (terminal_rate_line M.jq))).mul M.price_rate
  rw [zero_add] at hr
  rw [show M.negBill = (fun t => -M.lo*((t-M.c)*(t-M.d)*(t-M.j))*M.paidWidth.eval t) by
    ext t
    rw [negBill,M.toFrame.low,neg_mul,neg_mul]]
  exact hr

end
end SPR.N9.FreePin.Layout
