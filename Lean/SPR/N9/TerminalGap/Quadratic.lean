import SPR.N9.TailQuad.Pair
import SPR.N9.TerminalDrop.Face

/-!
# The last two heights bound the first logarithmic slope

Keep the loss from the quadratic leading term. The derivative is taken
at the earlier of the two terminal contacts.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Shift SPR.N8 Fourth

theorem exact_quadratic {L : ℝ[X]} (hd : L.natDegree ≤ 2) (p q : ℝ) :
    L.eval q = L.eval p + (q-p) * L.derivative.eval p + (q-p)^2 * L.coeff 2 := by
  have ht := L.natDegree_derivative_le
  rw [eval_eq_sum_range' (show L.natDegree < 3 by omega),
    eval_eq_sum_range' (show L.natDegree < 3 by omega),
    eval_eq_sum_range' (show L.derivative.natDegree < 2 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  ring

namespace Tail
variable {M : Layout} {L : ℝ[X]} (H : M.Tail L)
include H

theorem first_cap :
    Middle.slope L M.seven.t + (M.sevenH.t-M.seven.t)*L.coeff 2/L.eval M.seven.t <
      1/(M.seven.t-M.D.w 4) := by
  have ht := H.cap
  rw [exact_quadratic H.bound.degree M.seven.t M.sevenH.t] at ht
  rw [Middle.slope,← add_div,div_lt_div_iff₀ H.posP (sub_pos.mpr M.sp₀)]
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr M.order_pq).le
  linear_combination ht

theorem at_price {b : Bool} (u : Pin M.D 7 b) :
    Rate u.t (fun t => M.upperSheet.eval t)
      (2*(1/(u.t-M.low.t)+1/(u.t-M.high.t)+1/(u.t-M.six.t)) +
        Middle.slope L u.t) := by
  have hp := H.stripped.pos (M.upper_positive u)
  have hu : Rate u.t (fun t => L.eval t) (Middle.slope L u.t) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ hp.ne']
    exact L.hasDerivAt _
  have hy := (M.six.right 7 (by decide) (by decide)).trans (u.left 7 (by decide) (by decide))
  have hb := M.order_by.trans hy
  simp_rw [H.reconstruction]
  exact (((terminal_rate_line (M.order_ab.trans hb)).mul (terminal_rate_line hb)).mul
    (terminal_rate_line hy)).square.mul hu

end Tail
end
end SPR.N9.FreePin.Layout
