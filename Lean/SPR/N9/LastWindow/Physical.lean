import SPR.N9.LastWindow.Rise
import SPR.N9.LastWindow.Cost
import SPR.N9.LastWindow.Pieces
import SPR.N9.LateMirror.Interval

/-!
# Two alternatives for the earlier terminal pin and a common lower bound

All comparisons are in physical distances, including in the
reciprocal chart. The proof uses the repeated-node inequality and
the off-contact inequality on exactly the same shape.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open LastWindow Polynomial SPR.N8
variable (M : Layout)

/-- If m approaches j, the first late pin is either close to j
or pays a quadratic cost determined by d. -/
theorem last_alternatives (h : 500 * M.lengthM ≤ M.lengthH) :
    25 * (M.seven.t - M.D.w 7) ≤ 27 * M.lengthM ∨
      16 * (M.D.w 7 - M.D.w 5) ^ 2 < 3468 * M.lengthM * (M.seven.t - M.D.w 7) ∧
      9 * (M.D.w 7 - M.D.w 5) < 4 * (M.seven.t - M.D.w 7) := by
  have ht := M.terminal_readings
  have hd := h.trans (sub_le_sub_left (M.ok.mono 5 6 (by decide) (by decide) (by decide)).le
    (M.D.w 7))
  have hy : 500 * M.lengthM ≤ M.sevenH.t - M.D.w 7 := by
    have hf := M.reflected_physical
    unfold lengthH at h
    linarith only [h, hf, M.gap_pos]
  rcases le_total (25 * (M.seven.t - M.D.w 7)) (27 * M.lengthM) with ha|ha
  · exact Or.inl ha
  have hb := M.order_by.trans ((M.six.right 7 (by decide) (by decide)).trans
    (M.seven.left 7 (by decide) (by decide)))
  have hx := LastWindow.large M.hermite_test hb (M.ok.mono 3 5 (by decide) (by decide)
    (by decide)) hd (M.six.right 7 (by decide) (by decide)) hy ha
  have he := M.unmarked_cost (by linarith only [ha, M.gap_pos])
  rw [← sub_add_sub_cancel M.seven.t (M.D.w 7) (M.D.w 5)] at he
  exact Or.inr ⟨LastWindow.big M.gap_pos hd ht.left hx he,
    LastWindow.far M.gap_pos hd ht.left hx he⟩

/-- The final contact clears nine quarters of the distance to h. -/
theorem nine_quarters (h : 500 * M.lengthM ≤ M.lengthH) :
    9 * M.lengthH < 4 * (M.sevenH.t - M.D.w 7) := by
  rcases M.last_alternatives h with ha|ha
  · exact LastWindow.small M.terminal_readings M.gap_pos M.gap_compare ha
  unfold lengthH
  linarith only [ha.2, M.order_pq, M.ok.mono 5 6 (by decide) (by decide) (by decide)]

namespace Tail
variable {M} {L : ℝ[X]} (H : M.Tail L) {t : ℝ}
include H

theorem shifted_floor (h : 500 * M.lengthM ≤ M.lengthH) (hd : M.D.w 5 ≤ t)
    (hj : t ≤ M.D.w 7) :
    L.coeff 2 * (M.D.w 7 - t + 9 * M.lengthH / 4) ^ 2 < L.eval t := by
  have hf := M.nine_quarters h
  have hp := M.terminal_readings.first_pos
  have hq := M.sevenH.left 7 (by decide) (by decide)
  have hu : M.lengthH ≤ M.D.w 7 - M.D.w 5 :=
    sub_le_sub_left (M.ok.mono 5 6 (by decide) (by decide) (by decide)).le _
  have hw := M.gaps.slope_test hq (H.at_pin M.sevenH) (raw_cap M.width_positive M.sevenH.pos)
    hd hj (H := M.lengthH) (by change 2 * M.lengthM ≤ _; linarith only [h, hp]) hu
    (by change _ ≤ M.sevenH.t - M.D.w 7; linarith only [hf, hp])
    (Or.inl (by change 3 * M.lengthM ≤ _; linarith only [h, hp]))
  have ht : 0 ≤ M.D.w 7 - t + 9 * M.lengthH / 4 := by linarith only [hj, hp]
  have hx : M.D.w 7 - t + 9 * M.lengthH / 4 ≤ M.sevenH.t - t := by linarith only [hf]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hx 2) H.positive.le)
    (H.last_above hj hw)

end Tail
end
end SPR.N9.FreePin.Layout
