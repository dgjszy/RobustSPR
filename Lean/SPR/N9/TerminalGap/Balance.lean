import SPR.N9.TerminalGap.Quadratic

/-!
# Stationarity of the penultimate readout at the physical scale

Use the same width at the point and in its derivative. The input is
the full four-corner nonnegativity on the positive axis.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Shift SPR.N8 Fourth Terminal.Frame Filter Topology

variable (M : Layout)

def deficit (t : ℝ) := -((M.D.P false).eval t * (M.D.W false).eval t)

theorem unpaid (t : ℝ) :
    M.upperSheet.eval t + M.deficit t = (M.D.Q false true).eval t := by
  simp only [deficit,upperSheet,Data.W,Data.Q,eval_add,eval_sub,eval_mul]
  ring

theorem width_positive : Middle.Width (M.D.W false) :=
  ⟨natDegree_sub_le_of_le (M.ok.deg _ _) (M.ok.deg _ _),M.ok.widths _,M.ok.pos _⟩

theorem before_rate {b : Bool} (u : Pin M.D 7 b) :
    Rate u.t M.deficit
      (1/(u.t-M.D.w 3)+1/(u.t-M.D.w 5)+1/(u.t-M.D.w 7) +
        Middle.slope (M.D.W false) u.t) := by
  have hw : Rate u.t (fun t => (M.D.W false).eval t)
      (Middle.slope (M.D.W false) u.t) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (M.ok.pos false _ u.pos).ne']
    exact (M.D.W false).hasDerivAt _
  have hf := (((terminal_rate_line (u.left 3 (by decide) (by decide))).mul
    (terminal_rate_line (u.left 5 (by decide) (by decide)))).mul
      (terminal_rate_line (u.left 7 (by decide) (by decide))))
  have hr := ((Rate.constant (-M.lo)).mul hf).mul hw
  rw [zero_add] at hr
  have e : M.deficit = fun t =>
      -M.lo * ((t-M.D.w 3)*(t-M.D.w 5)*(t-M.D.w 7)) * (M.D.W false).eval t := by
    ext t
    rw [deficit,M.ok.lo_factor]
    simp only [lo,eval_mul,eval_C,eval_sub,eval_X,neg_mul]
  rw [e]
  exact hr

namespace Tail
variable {M} {L : ℝ[X]} (H : M.Tail L)
include H

theorem balance_pin {b : Bool} (u : Pin M.D 7 b) :
    2*(1/(u.t-M.low.t)+1/(u.t-M.high.t)+1/(u.t-M.six.t)) +
        Middle.slope L u.t =
    1/(u.t-M.D.w 3)+1/(u.t-M.D.w 5)+1/(u.t-M.D.w 7) +
        Middle.slope (M.D.W false) u.t := by
  have hz : M.upperSheet.eval u.t + M.deficit u.t = 0 := by
    rw [M.unpaid,u.zero _ _ (by decide) (by decide)]
  refine (H.at_price u).equal (M.before_rate u) ?_ hz (M.upper_positive u)
  filter_upwards [lt_mem_nhds u.pos] with t ht
  change M.upperSheet.eval u.t + M.deficit u.t ≤ M.upperSheet.eval t + M.deficit t
  rw [hz,M.unpaid]
  exact (M.ok.sheet false true).nonneg _ ht.le

end Tail
end
end SPR.N9.FreePin.Layout
