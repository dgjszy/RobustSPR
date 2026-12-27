import SPR.N9.ArcPair.Ceiling
import SPR.N9.ArcPrice.Physical

/-!
# Two tests on the original residual using only positions before j

The last quartic root is needed only for the second test. No translation
of a leading coefficient or a width coefficient is used.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Terminal
variable (M : Layout)

def lengthJ := M.D.w 8 - M.D.w 7
def lengthH := M.D.w 7 - M.D.w 6
def lengthM := M.D.w 7 - M.six.t
def lengthG := M.j - M.γ

theorem terminal_readings :
    ArcPair.Readings M.lengthJ M.lengthH M.lengthG (M.seven.t - M.D.w 7)
      (M.sevenH.t - M.D.w 7) := by
  have he := M.toFrame.late_readings
  unfold lengthJ lengthH lengthG
  simp only [Frame.j, Frame.l, Frame.h, Frame.p, Frame.q, sub_sub_sub_cancel_right] at he ⊢
  exact he

theorem gap_compare : M.lengthM < M.lengthG := by
  have hh := sub_lt_sub_left (M.γn.trans M.ny) M.j
  unfold lengthM lengthG
  simpa only [Frame.j, Frame.y, sub_sub_sub_cancel_right] using hh

theorem gap_pos : 0 < M.lengthM := sub_pos.mpr (M.six.right 7 (by decide) (by decide))

namespace Tail
variable {M} {L : ℝ[X]} (H : M.Tail L) {r t U a E : ℝ}
include H

/-- Uniform strict bound, including t = j. -/
theorem root_floor (hr : 0 < r) (hb : r ^ 2 ≤ M.lengthH * M.lengthM)
    (ht : M.D.w 4 ≤ t) (hj : t ≤ M.D.w 7) :
    L.coeff 2 * (Real.sqrt ((M.D.w 7 - t) * (M.D.w 7 - t + r)) +
      Real.sqrt (2 * r ^ 2)) ^ 2 < L.eval t := by
  have hd := hb.trans (mul_le_mul_of_nonneg_left M.gap_compare.le M.terminal_readings.first_pos.le)
  have he := M.terminal_readings.square hr hd (sub_nonneg.mpr hj)
  rw [sub_add_sub_cancel',sub_add_sub_cancel'] at he
  have hl := H.lower t ht (hj.trans_lt (M.seven.left 7 (by decide) (by decide)))
  rw [← H.top] at hl
  exact (mul_lt_mul_of_pos_left he H.positive).trans hl

theorem sum_upper (ht : M.D.w 4 ≤ t) (hj : t < M.D.w 7)
    (hc : L.eval t ≤ L.coeff 2 * ((M.D.w 7 - t) ^ 2 + (M.D.w 7 - t) * U + M.arcCost)) :
    M.seven.t - M.D.w 7 + (M.sevenH.t - M.D.w 7) < U := by
  have hl := H.lower t ht (hj.trans (M.seven.left 7 (by decide) (by decide)))
  rw [← H.top] at hl
  have hs := lt_of_mul_lt_mul_left (hl.trans_le hc) H.positive.le
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hj).le
  linarith only [M.arc_lt,hs]

theorem weighted_window (ht : M.D.w 4 ≤ t) (hj : t < M.D.w 7)
    (hc : L.eval t ≤ L.coeff 2 * ((M.D.w 7 - t) ^ 2 + (M.D.w 7 - t) * U + M.arcCost))
    (hz : U < M.lengthJ) (ha : 0 < a) (hl : a ≤ 1)
    (hw : U ^ 2 ≤ a * ((U + M.lengthH) * (U + M.lengthM)))
    (he : a * M.lengthJ ^ 2 ≤ 4 * (M.lengthJ - U) * (E - (1 - a) * U)) :
    4 * M.lengthJ * M.lengthH * M.lengthM < U ^ 2 * E := by
  have hs := H.sum_upper ht hj hc
  have R := M.terminal_readings
  have hp := (add_pos R.left (R.left.trans R.step)).trans hs
  have hm := mul_le_mul_of_nonneg_left (add_le_add_right M.gap_compare.le U)
    (add_pos hp R.first_pos).le
  exact (mul_lt_mul_of_pos_left M.gap_compare
    (mul_pos (mul_pos (by norm_num) (hp.trans hz)) R.first_pos)).trans
      (R.ceiling hs hz ha hl (hw.trans (mul_le_mul_of_nonneg_left hm ha.le)) he)

end Tail
end
end SPR.N9.FreePin.Layout
