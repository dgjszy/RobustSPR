import SPR.N9.TerminalGap.Spread
import SPR.N9.TerminalGap.Balance

/-!
# A spacing inequality for the actual terminal pair

No upper bound on the separation of the two terminal points is needed.
The relative derivative comparison uses both rows of the same corner.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Shift TerminalGap SPR.N8

variable (M : Layout)

def gaps : TerminalGap.Roots where
  a := M.low.t
  b := M.high.t
  c := M.D.w 3
  s := M.D.w 4
  d := M.D.w 5
  m := M.six.t
  j := M.D.w 7
  pa := M.low.pos
  ab := M.order_ab
  bc := M.high.right 3 (by decide) (by decide)
  cs := M.ok.mono 3 4 (by decide) (by decide) (by decide)
  sd := M.ok.mono 4 5 (by decide) (by decide) (by decide)
  dm := M.six.left 5 (by decide) (by decide)
  mj := M.six.right 7 (by decide) (by decide)

namespace Tail
variable {M} {L : ℝ[X]} (H : M.Tail L)
include H

theorem at_pin {b : Bool} (u : Pin M.D 7 b) :
    M.gaps.Station u.t (Middle.slope L u.t) (Middle.slope (M.D.W false) u.t) :=
  H.balance_pin u

theorem first_gap : M.D.w 7 - M.six.t < 4 * (M.seven.t - M.D.w 7) := by
  have hv := div_pos (mul_pos (sub_pos.mpr M.order_pq) H.positive) H.posP
  exact M.gaps.first (M.seven.left 7 (by decide) (by decide))
    (M.width_positive.slope_nonneg M.seven.pos) (H.at_pin M.seven)
    ((lt_add_of_pos_right _ hv).trans H.first_cap)

theorem room :
    Room M.seven.t M.sevenH.t (M.D.w 7) M.six.t (M.D.w 4) := by
  have h₁ := exact_quadratic H.bound.degree M.seven.t M.sevenH.t
  have h₂ := exact_quadratic H.bound.degree M.sevenH.t M.seven.t
  refine M.gaps.room (M.seven.left 7 (by decide) (by decide)) M.order_pq
    (H.at_pin M.seven) (H.at_pin M.sevenH)
    (M.width_positive.slope_nonneg M.seven.pos)
    (M.width_positive.slope_nonneg M.sevenH.pos)
    (M.width_positive.slope_change M.seven.pos M.order_pq)
    H.posP H.posQ H.positive H.cap ?_ ?_
  · rw [Middle.slope,mul_div_cancel₀ _ H.posP.ne']
    linear_combination h₁
  · rw [Middle.slope,mul_div_cancel₀ _ H.posQ.ne']
    linear_combination h₂

/-- When the preceding interval is long, use a factor three halves. -/
theorem spread (ht : 20 * (M.D.w 7 - M.six.t) ≤ M.D.w 7 - M.D.w 4) :
    9 * (M.D.w 7 - M.six.t) ^ 2 <
      4 * ((M.seven.t - M.D.w 7) * (M.sevenH.t - M.D.w 7)) := by
  have h₁ := exact_quadratic H.bound.degree M.seven.t M.sevenH.t
  have h₂ := exact_quadratic H.bound.degree M.sevenH.t M.seven.t
  refine M.gaps.spread (M.seven.left 7 (by decide) (by decide)) M.order_pq
    (H.at_pin M.seven) (H.at_pin M.sevenH)
    (M.width_positive.slope_nonneg M.seven.pos)
    (M.width_positive.slope_nonneg M.sevenH.pos)
    (M.width_positive.slope_change M.seven.pos M.order_pq)
    H.posP H.posQ H.positive H.cap ?_ ?_ ht
  · rw [Middle.slope,mul_div_cancel₀ _ H.posP.ne']
    linear_combination h₁
  · rw [Middle.slope,mul_div_cancel₀ _ H.posQ.ne']
    linear_combination h₂

end Tail

/-- The geometric mean is larger than three sevenths of the preceding
gap. If the second weak quartic root is far enough left, use one instead. -/
theorem separation :
    let p := M.seven.t
    let q := M.sevenH.t
    let j := M.D.w 7
    let m := M.six.t
    let s := M.D.w 4
    j - m < 4 * (p - j) ∧ 9 * (j - m)^2 < 49 * ((p - j) * (q - j)) ∧
      (13 * (j - m) ≤ 4 * (j - s) → (j - m)^2 < (p - j) * (q - j)) := by
  obtain ⟨L,h⟩ := M.obtain_tail
  have hp := M.seven.left 7 (by decide) (by decide)
  have hm := M.six.right 7 (by decide) (by decide)
  have hs := M.six.left 4 (by decide) (by decide)
  exact ⟨h.first_gap,TerminalGap.basic hp M.order_pq hm hs h.room,
    TerminalGap.far hp M.order_pq hm hs h.room⟩

end
end SPR.N9.FreePin.Layout
