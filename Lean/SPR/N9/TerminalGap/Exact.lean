import SPR.N9.TerminalGap.Price
import SPR.N9.TerminalGap.Single

/-!
# An upper-triple restriction involving only the later trial point

A nonnegative derivative at the final contact suffices. At a negative
derivative one still has the disjunction with the explicit square cost.
-/
namespace SPR.N9.FreePin.Layout.Tail
open Polynomial SPR.N8 TerminalGap
noncomputable section

variable {M : Layout} {L : ℝ[X]} (H : M.Tail L)
include H

theorem test :
    let p := M.seven.t
    let q := M.sevenH.t
    let j := M.D.w 7
    let a := M.low.t
    let m := M.six.t
    let z := 2 * charge p q m + 5 * charge p q a
    charge p q j < z + charge p q (M.D.w 4) ∨
      (Middle.slope L q < 0 ∧ charge p q j < z + penalty (j - m) (j - a) ^ 2) := by
  have h₁ := exact_quadratic H.bound.degree M.seven.t M.sevenH.t
  have h₂ := exact_quadratic H.bound.degree M.sevenH.t M.seven.t
  refine M.gaps.fine (M.seven.left 7 (by decide) (by decide)) M.order_pq
    (H.at_pin M.seven) (H.at_pin M.sevenH)
    (M.width_positive.slope_nonneg M.seven.pos)
    (M.width_positive.slope_nonneg M.sevenH.pos)
    (M.width_positive.slope_change M.seven.pos M.order_pq)
    H.posP H.posQ H.positive H.cap ?_ ?_
  · rw [Middle.slope,mul_div_cancel₀ _ H.posP.ne']
    linear_combination h₁
  · rw [Middle.slope,mul_div_cancel₀ _ H.posQ.ne']
    linear_combination h₂

theorem last_test (hd : 0 ≤ L.derivative.eval M.sevenH.t) :
    let q := M.sevenH.t
    charge q q (M.D.w 7) < 2 * charge q q M.six.t + 5 * charge q q M.low.t +
      charge q q (M.D.w 4) := by
  have hb : 0 ≤ Middle.slope L M.sevenH.t := div_nonneg hd H.posQ.le
  have h := H.test.resolve_right (fun u => (not_lt.mpr hb) u.1)
  exact at_last (M.seven.left 7 (by decide) (by decide)) M.order_pq
    (M.low.right 7 (by decide) (by decide))
    (M.six.right 7 (by decide) (by decide))
    (M.ok.mono 4 7 (by decide) (by decide) (by decide)) h

end
end SPR.N9.FreePin.Layout.Tail
