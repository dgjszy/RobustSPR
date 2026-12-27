import SPR.N9.BodyTangent.Drop
import SPR.N9.SupportCut.Physical

/-!
# The quartic remainder test in either physical orientation
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Filter Topology PinCone Terminal.Frame

variable (M : Layout)

def bodyFrame : BodyTangent.Frame where
  z := M.first.t
  c := M.D.w 3
  s := M.D.w 4
  u := M.four.t
  v := M.fourH.t
  d := M.D.w 5
  x := M.five.t
  j := M.D.w 7
  zp := M.first.pos
  zc := M.first.right 3 (by decide) (by decide)
  cs := M.ok.mono 3 4 (by decide) (by decide) (by decide)
  su := M.four.left 4 (by decide) (by decide)
  uv := M.order_uv
  vd := M.fourH.right 5 (by decide) (by decide)
  dx := M.five.left 5 (by decide) (by decide)
  xj := M.five.right 7 (by decide) (by decide)

theorem body_split {H : ℝ[X]} (h : Pair (M.D.Q true false) H M.first.t M.five.t)
    (t : ℝ) :
    M.bodyFrame.denominator t * H.eval t -
        M.lo * M.bodyFrame.numerator t * (M.D.W false).eval t =
      (M.D.Q false false).eval t := by
  have he : M.bodyFrame.denominator t = square M.first.t M.five.t t := by
    simp only [bodyFrame, BodyTangent.Frame.denominator, square]
    ring
  rw [he,← h.read]
  unfold Shift.Data.Q Shift.Data.W
  rw [M.ok.lo_factor]
  simp only [lo, eval_add, eval_sub, eval_C, eval_X,
    eval_mul, bodyFrame, BodyTangent.Frame.numerator]
  ring

/-- An actual realization forces a negative quadratic at the earlier location. -/
theorem negative_body (hl : M.bodyFrame.live (M.D.W false)) :
    ∃ H : ℝ[X], Pair (M.D.Q true false) H M.first.t M.five.t ∧
      CutPrice.bend H M.four.t M.fourH.t < 0 := by
  have ht : M.first.t < M.five.t :=
    (M.first.right 4 (by decide) (by decide)).trans (M.five.left 4 (by decide) (by decide))
  obtain ⟨H, h⟩ := PinCone.pair (M.ok.sheet true false) M.first.pos ht
    (M.first.zero _ _ (by decide) (by decide)) (M.five.zero _ _ (by decide) (by decide))
  refine ⟨H, h, M.bodyFrame.negative M.width_positive M.lop ?_ ?_ ?_ h.sheet.degree hl⟩
  · exact sub_eq_zero.mp ((M.body_split h M.four.t).trans
      (M.four.zero false false (by decide) (by decide)))
  · exact sub_eq_zero.mp ((M.body_split h M.fourH.t).trans
      (M.fourH.zero false false (by decide) (by decide)))
  filter_upwards [lt_mem_nhds M.fourH.pos] with t ht'
  apply sub_nonneg.mp
  rw [M.body_split h]
  exact (M.ok.sheet false false).nonneg t ht'.le

end
end SPR.N9.FreePin.Layout
