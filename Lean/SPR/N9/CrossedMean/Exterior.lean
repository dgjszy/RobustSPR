import SPR.N9.CrossedPrice.Physical

/-!
# Keep the last exterior reading after moving the fourth pin

The nonnegative lower spectrum at the last cubic root is known without
the unknown width because the cubic vanishes there.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial PinCone

variable (M : Layout) {J : ℝ[X]}

def last_at (t : ℝ) :=
  let j := M.D.w 7
  (M.D.Q true false).eval j / square t M.fourH.t j

theorem charge_at {t : ℝ} (hu : t < M.four.t)
    (h : PinCone.Pair (M.D.Q false false) J M.four.t M.fourH.t) :
    M.last_at t ≤ J.eval (M.D.w 7) := by
  have hv := M.fourH.right 7 (by decide) (by decide)
  have hj := M.ok.wpos 7 (by decide) (by decide)
  have hm := h.sheet.nonneg _ hj.le
  have hr : (M.D.Q true false).eval (M.D.w 7) = (M.D.Q false false).eval (M.D.w 7) := by
    simp only [Shift.Data.Q, eval_add, eval_mul, M.ok.weak false 7 (by decide) (by decide)
      (by decide), zero_mul]
  have hp := sub_pos.mpr hv
  have hh := sub_pos.mpr (M.order_uv.trans hv)
  have hs := sub_pos.mpr (hu.trans (M.order_uv.trans hv))
  dsimp only [last_at]
  rw [hr, h.read, div_le_iff₀ (show 0 < square t M.fourH.t (M.D.w 7)
      from sq_pos_of_pos (mul_pos hs hp)), mul_comm (J.eval _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hh hp).le
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hu.le _) hp.le) _) hm

def last_min := M.last_at (M.D.w 4)

theorem charge_bound (h : PinCone.Pair (M.D.Q false false) J M.four.t M.fourH.t) :
    M.last_min ≤ J.eval (M.D.w 7) :=
  M.charge_at (M.four.left 4 (by decide) (by decide)) h

end
end SPR.N9.FreePin.Layout
