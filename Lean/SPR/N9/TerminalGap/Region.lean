import SPR.N9.TerminalGap.Exact
import SPR.N9.TerminalGap.Decline
import SPR.N9.TerminalDrop.Physical
import SPR.General.RadiusBound.AxisWronskian

/-!
# A physical region forcing a decreasing upper residual

Here all lengths are in the raw chart. The earlier bound on the
terminal distance is invariant under translation to the first true root.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial SPR.N8 SPR.General.RadiusBound Terminal.Frame

theorem raw_cap {E : ℝ[X]} (h : Middle.Width E) {t : ℝ} (ht : 0 < t) :
    Middle.slope E t ≤ 4 / t := by
  rw [Middle.slope,div_le_div_iff₀ (h.pos _ ht) ht,mul_comm _ t,← eval_euler]
  let n := E.natDegree + (euler E).natDegree + 1
  have hd : E.natDegree < n := by unfold n; omega
  have he : (euler E).natDegree < n := by unfold n; omega
  rw [eval_eq_sum_range' hd,eval_eq_sum_range' he,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_euler]
  by_cases hi : i ≤ 4
  · have hi' : (i:ℝ) ≤ 4 := by exact_mod_cast hi
    have e := mul_le_mul_of_nonneg_right hi' (mul_nonneg (h.coeff i) (pow_pos ht i).le)
    linarith only [e]
  rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (lt_of_not_ge hi))]
  simp

theorem raw_distance (M : Layout) :
    (M.sevenH.t - M.D.w 7) ^ 2 ≤ M.D.w 7 * (M.D.w 7 - M.D.w 5) := by
  have h := M.narrow_tail
  change (M.sevenH.t - M.zero - (M.D.w 7 - M.zero)) ^ 2 <
    (M.D.w 7 - M.zero - (M.first.t - M.zero)) *
    (M.D.w 7 - M.zero - (M.five.t - M.zero)) at h
  simp only [sub_sub_sub_cancel_right] at h
  exact h.le.trans (mul_le_mul (sub_le_self _ M.first.pos.le)
    (sub_le_sub_left (M.five.left 5 (by decide) (by decide)).le _)
    (sub_nonneg.mpr (M.five.right 7 (by decide) (by decide)).le)
    (M.ok.wpos 7 (by decide) (by decide)).le)

namespace Tail
variable {M : Layout} {L : ℝ[X]} (H : M.Tail L)
include H

/-- The three geometric hypotheses use only earlier rows. -/
theorem decline (hw : 5 * (M.D.w 7 - M.high.t) ≤ 8 * (M.D.w 7 - M.D.w 5))
    (hl : 9 * (M.D.w 7 - M.six.t) ≤ M.D.w 7 - M.D.w 5)
    (hu : 4 * (M.D.w 7 - M.D.w 5) ≤ M.D.w 7) : L.derivative.eval M.sevenH.t < 0 := by
  by_contra! hd
  exact M.gaps.decline (M.sevenH.left 7 (by decide) (by decide))
    (raw_cap M.width_positive M.sevenH.pos) (H.at_pin M.sevenH)
    (div_nonneg hd H.posQ.le) hw hl hu M.raw_distance (H.last_test hd)

end Tail
end
end SPR.N9.FreePin.Layout
