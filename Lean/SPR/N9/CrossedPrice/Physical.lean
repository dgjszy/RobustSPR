import SPR.N9.CrossedPrice.Jet
import SPR.N9.PinCone.Layout

/-!
# The first and sixth observations in the lower pair chart

Both are double zeros of S. Their widths belong to the same physical box.
Nothing is shifted to the first contact in this argument.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial CrossedPrice Terminal.Frame Filter Topology PinCone

variable (M : Layout) {J : ℝ[X]}

def along (J : ℝ[X]) (t : ℝ) :=
  Jet J (M.D.W false) (M.D.w 3) (M.D.w 5) M.four.t M.fourH.t (M.D.w 7) M.lo t

theorem across (h : PinCone.Pair (M.D.Q false false) J M.four.t M.fourH.t)
    {t : ℝ} (ht : t < M.D.w 7) :
    denom M.four.t M.fourH.t t * view J (M.D.w 7) t -
      M.lo * axes (M.D.w 3) (M.D.w 5) t * (M.D.W false).eval t =
      (M.D.Q true false).eval t / (M.D.w 7 - t) := by
  have e := h.read t
  unfold Shift.Data.Q at e
  simp only [eval_add, eval_mul] at e
  unfold denom view axes Shift.Data.W Shift.Data.Q
  simp only [eval_add, eval_mul, eval_sub]
  rw [show ((M.four.t - t) * (M.fourH.t - t)) ^ 2 = square M.four.t M.fourH.t t by
    unfold square; ring,← mul_div_assoc,← e, M.ok.lo_factor]
  simp only [lo, eval_mul, eval_C, eval_sub, eval_X]
  have hr := sub_pos.mpr ht
  field_simp
  ring

theorem original_jet (h : PinCone.Pair (M.D.Q false false) J M.four.t M.fourH.t)
    {t : ℝ} (hp : 0 < t) (ht : t < M.D.w 7)
    (hc : t ≠ M.D.w 3) (hd : t ≠ M.D.w 5)
    (hu : t ≠ M.four.t) (hv : t ≠ M.fourH.t) (hz : (M.D.Q true false).eval t = 0) :
    M.along J t := by
  apply CrossedPrice.extract h.sheet.degree ht hc hd hu hv
  · apply sub_eq_zero.mp
    rw [M.across h ht, hz, zero_div]
  filter_upwards [lt_mem_nhds hp, gt_mem_nhds ht] with y hy hj
  apply sub_nonneg.mp
  rw [M.across h hj]
  exact div_nonneg ((M.ok.sheet true false).nonneg y hy.le) (sub_nonneg.mpr hj.le)

theorem early_late (h : PinCone.Pair (M.D.Q false false) J M.four.t M.fourH.t) :
    M.along J M.first.t ∧ M.along J M.five.t := by
  have hu := (M.first.right 3 (by decide) (by decide)).trans
    (M.four.left 3 (by decide) (by decide))
  constructor
  · exact M.original_jet h M.first.pos (M.first.right 7 (by decide) (by decide))
      (M.first.right 3 (by decide) (by decide)).ne (M.first.right 5 (by decide) (by decide)).ne
      hu.ne (hu.trans M.order_uv).ne (M.first.zero _ _ (by decide) (by decide))
  exact M.original_jet h M.five.pos (M.five.right 7 (by decide) (by decide))
    (M.five.left 3 (by decide) (by decide)).ne' (M.five.left 5 (by decide) (by decide)).ne'
    (M.order_uv.trans M.order_vx).ne' M.order_vx.ne' (M.five.zero _ _ (by decide) (by decide))

end
end SPR.N9.FreePin.Layout
