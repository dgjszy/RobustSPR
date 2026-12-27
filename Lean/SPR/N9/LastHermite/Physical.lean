import SPR.N9.LastHermite.Pair
import SPR.N9.TerminalGap.Balance

/-!
# Applying the two-point Hermite test on both actual FreePin charts

The paired zeros of the lower odd, upper even corner are read before
translation. No independent choice of a width at the two pins occurs.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Shift Terminal.Frame LastHermite Filter Topology
variable (M : Layout)

def lastBody := cubic (M.D.w 3) (M.D.w 5) (M.D.w 7) M.six.t
def lastWeight := weight M.low.t M.high.t M.lo (M.D.W false)

namespace Tail
variable {M} {L : ℝ[X]} (H : M.Tail L)
include H

theorem factor_last {t : ℝ} (ht : M.six.t < t) :
    (M.D.Q false true).eval t =
      ((t - M.low.t) * (t - M.high.t) * (t - M.six.t)) ^ 2 *
        (L.eval t - M.lastBody t * M.lastWeight t) := by
  have hb := M.order_by.trans ht
  rw [← M.unpaid, H.reconstruction, mul_sub _ (L.eval t), lastBody, lastWeight,
    mult_eq (M.order_ab.trans hb) hb ht, deficit, M.ok.lo_factor]
  simp only [lo, eval_mul, eval_C, eval_sub, eval_X]
  ring

theorem last_touch {B : Bool} (u : Pin M.D 7 B) : Touch L M.lastBody M.lastWeight u.t := by
  have ht := (M.six.right 7 (by decide) (by decide)).trans (u.left 7 (by decide) (by decide))
  have hs {t : ℝ} (h : M.six.t < t) :
      0 < ((t - M.low.t) * (t - M.high.t) * (t - M.six.t)) ^ 2 := by
    have hb := M.order_by.trans h
    exact pow_pos (mul_pos (mul_pos (sub_pos.mpr (M.order_ab.trans hb))
      (sub_pos.mpr hb)) (sub_pos.mpr h)) _
  constructor
  · have he := u.zero false true (by decide) (by decide)
    rw [H.factor_last ht] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hs ht).ne')
  · filter_upwards [lt_mem_nhds ht] with t h
    have he := (M.ok.sheet false true).nonneg _ (M.six.pos.trans h).le
    rw [H.factor_last h] at he
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (hs h))

end Tail

/-- Joint restriction on the two last locations, independent of both shapes. -/
theorem hermite_test :
    Test M.high.t (M.D.w 3) (M.D.w 5) (M.D.w 7) M.six.t M.seven.t M.sevenH.t := by
  obtain ⟨L, H⟩ := M.obtain_tail
  exact necessary M.width_positive H.bound.degree M.low.pos M.order_ab
    (M.high.right 3 (by decide) (by decide))
    (M.ok.mono 3 5 (by decide) (by decide) (by decide))
    (M.six.left 5 (by decide) (by decide)) (M.six.right 7 (by decide) (by decide))
    (M.seven.left 7 (by decide) (by decide)) M.order_pq M.lop
    (H.last_touch M.seven) (H.last_touch M.sevenH)

end
end SPR.N9.FreePin.Layout
