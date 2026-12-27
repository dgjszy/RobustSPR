import SPR.N9.CrossedMean.Above
import SPR.N9.CrossedMean.Screen

/-!
# The earlier fourth - cell reading and a movable pole comparison

Use exactly the jet used in the affine cost. A lower barrier on an
initial part of the gap moves both exterior bounds at once.
-/
namespace SPR.N9.FreePin.Layout
open Polynomial FourValues CrossedMean Terminal.Frame
noncomputable section

variable (M : Layout) {rev : Bool}

def highFee (rev : Bool) (t : ℝ) :=
  let v := M.fourH.t
  left rev (t / v) * M.paid + tilt rev (t / v) * v * M.paidSlope

theorem upper_fee (hm : MonicChart M.D rev) {t : ℝ} (ht : 0 ≤ t) :
    M.lo * (M.D.W false).eval t ≤ M.highFee rev t := by
  dsimp only [highFee]
  rw [M.paid_pair]
  apply mul_le_mul_of_nonneg_left _ M.lop.le
  apply majorant M.width_positive M.fourH.pos
  intro i hi hp
  apply CrossedMean.chord ht M.fourH.pos rev i hi
  intro hr
  subst rev
  by_contra! hzero
  obtain rfl : i = 0 := by omega
  exact hp.ne' hm.missing

theorem actual_fee (hm : MonicChart M.D rev) :
    M.profile M.four.t ≤ (M.D.w 5 - M.four.t) * M.highFee rev M.four.t := by
  rw [M.equal_at M.four, tariff, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (M.upper_fee hm M.four.pos.le)
    (sub_nonneg.mpr (M.four.right 5 (by decide) (by decide)).le)

/-- In particular the barrier can be tested after clearing the positive
denominator on the entire weak-root gap. -/
theorem shift_test (hm : MonicChart M.D rev) {t : ℝ}
    (h : ∀ y, M.D.w 4 < y → y ≤ t → y < M.fourH.t →
      (M.D.w 5 - y) * M.highFee rev y < M.profile y) :
    t < M.four.t := by
  by_contra! hn
  exact (not_lt.mpr (M.actual_fee hm))
    (h _ (M.four.left 4 (by decide) (by decide)) hn M.order_uv)

end
end SPR.N9.FreePin.Layout
