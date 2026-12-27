import SPR.N9.PolarGap.Extend
import SPR.N9.PinCone.Layout

/-!
# Returning to both physical readings of the free pair

The cubic leading coefficient scales the width, including any fourth
coefficient on the reversed chart. No translations of widths are used.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Shift Terminal.Frame

variable (M : Layout)

def actualWidth : ℝ[X] := C M.lo * M.D.W false

theorem gap_identity {J : ℝ[X]}
    (h : PinCone.Pair (M.D.Q false true) J M.seven.t M.sevenH.t) (t : ℝ) :
    PolarGap.difference J M.actualWidth (M.D.w 3) (M.D.w 5) (M.D.w 7)
      M.seven.t M.sevenH.t t = (M.D.Q true true).eval t := by
  unfold PolarGap.difference
  rw [← show (M.D.Q false true).eval t =
    ((t-M.seven.t)*(t-M.sevenH.t))^2 * J.eval t from h.read t]
  unfold Data.Q actualWidth Data.W
  rw [M.ok.lo_factor]
  simp only [lo,PolarGap.cross,eval_mul,eval_sub,eval_C,eval_X,eval_add]
  ring

/-- Uniform strict late separation, using just the three upper and
two last actual zeros and nonnegativity of a single width. -/
theorem polar_gaps :
    PolarGap.Gaps M.low.t M.six.t (M.D.w 7) M.seven.t M.sevenH.t := by
  obtain ⟨J,h⟩ := PinCone.pair (M.ok.sheet false true) M.seven.pos M.order_pq
    (M.seven.zero _ _ (by decide) (by decide)) (M.sevenH.zero _ _ (by decide) (by decide))
  have hw (i : ℕ) : 0 ≤ M.actualWidth.coeff i := by
    rw [actualWidth,coeff_C_mul]
    exact mul_nonneg M.lop.le (M.ok.widths false i)
  have hw' (t : ℝ) (ht : 0 < t) : 0 < M.actualWidth.eval t := by
    rw [actualWidth,eval_mul,eval_C]
    exact mul_pos M.lop (M.ok.pos false t ht)
  refine PolarGap.both M.low.pos M.order_ab
    (M.high.right 3 (by decide) (by decide))
    (M.ok.mono 3 5 (by decide) (by decide) (by decide))
    (M.six.left 5 (by decide) (by decide)) (M.six.right 7 (by decide) (by decide))
    (M.seven.left 7 (by decide) (by decide)) M.order_pq hw hw' h.sheet.degree ?_ ?_ ?_ ?_
  · intro x hx
    rw [M.gap_identity h]
    exact (M.ok.sheet true true).nonneg x hx
  · rw [M.gap_identity h,M.low.zero _ _ (by decide) (by decide)]
  · rw [M.gap_identity h,M.high.zero _ _ (by decide) (by decide)]
  · rw [M.gap_identity h,M.six.zero _ _ (by decide) (by decide)]

theorem polar_gap :
    (M.D.w 7 - M.six.t) ^ 2 < (M.seven.t - M.D.w 7) * (M.sevenH.t - M.D.w 7) :=
  M.polar_gaps.1

end
end SPR.N9.FreePin.Layout
