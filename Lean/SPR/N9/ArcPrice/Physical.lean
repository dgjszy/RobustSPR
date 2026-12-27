import SPR.N9.ArcPrice.Steep
import SPR.N9.ArcPair.Physical
import SPR.N9.TrueGain.Residual

/-!
# The left - hand quadratic value and the final derivative in the same chart
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial SPR.N8
variable (M : Layout)

/-- A product threshold using the actual upper triple in place of the true root. -/
def arcCost := 2 * (M.D.w 7 - M.D.w 6) * (M.D.w 7 - M.six.t)

theorem arc_lt : M.arcCost < (M.seven.t - M.D.w 7) * (M.sevenH.t - M.D.w 7) := by
  have h := M.toFrame.late_products.1
  have hv := sub_lt_sub_left (M.γn.trans M.ny) M.j
  have hj := sub_pos.mpr (M.hn.trans (M.ny.trans M.yj))
  have h₁ := (mul_lt_mul_of_pos_left hv (mul_pos (by norm_num : (0:ℝ) < 2) hj)).trans h
  simp only [Terminal.Frame.j, Terminal.Frame.h, Terminal.Frame.y, Terminal.Frame.p,
    Terminal.Frame.q, sub_sub_sub_cancel_right] at h₁
  exact h₁

namespace Tail
variable {M} {L : ℝ[X]} (H : M.Tail L) {r U : ℝ}
include H

theorem late_window
    (hl : L.eval (M.D.w 4) ≤ L.coeff 2 *
      ((M.D.w 7 - M.D.w 4) ^ 2 + (M.D.w 7 - M.D.w 4) * U + M.arcCost)) :
    M.sevenH.t - M.D.w 7 < U := by
  have h₁ := M.ok.mono 4 7 (by decide) (by decide) (by decide)
  have h₂ := M.seven.left 7 (by decide) (by decide)
  apply ArcPrice.right h₁ h₂ M.arc_lt
  have he := H.lower (M.D.w 4) le_rfl (h₁.trans h₂)
  rw [← H.top] at he
  exact lt_of_mul_lt_mul_left (he.trans_le hl) H.positive.le

/-- Earlier rows force the upper quadratic to have negative derivative
even beyond the last cubic root. -/
theorem arc_slope (hr : 0 < r) (hr' : r ^ 2 ≤ M.arcCost)
    (hl : L.eval (M.D.w 4) ≤ L.coeff 2 *
      ((M.D.w 7 - M.D.w 4) ^ 2 + (M.D.w 7 - M.D.w 4) * U + M.arcCost))
    (hw : M.gaps.short r U) :
    L.derivative.eval (M.D.w 7) + 2 * L.coeff 2 * r < 0 := by
  have hp := M.seven.left 7 (by decide) (by decide)
  have hq := hp.trans M.order_pq
  have h₂ := mul_lt_mul_of_pos_right (sub_lt_sub_right M.order_pq (M.D.w 7))
    (sub_pos.mpr hq)
  rw [← pow_two] at h₂
  have h₃ := lt_of_pow_lt_pow_left₀ 2 (sub_pos.mpr hq).le (hr'.trans_lt (M.arc_lt.trans h₂))
  have h := M.gaps.down hq (raw_cap M.width_positive M.sevenH.pos)
    (H.at_pin M.sevenH) hr h₃ (H.late_window hl) hw
  have he : L.derivative.eval M.sevenH.t < 0 := by
    by_contra! hu
    exact h.not_ge (div_nonneg hu H.posQ.le)
  rw [rate_shift H.bound.degree (M.D.w 7) M.sevenH.t] at he
  linarith only [he, mul_lt_mul_of_pos_left h₃ H.positive]

end Tail
end
end SPR.N9.FreePin.Layout
